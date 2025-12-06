/**
 * Concentric Circles Visualization Tool
 * 
 * A self-contained web application that visualizes animated concentric circles
 * with numbers that dynamically change based on their angular position.
 * 
 * Architecture:
 * - State-driven: All UI controls update a central state object
 * - SVG-based rendering: Uses SVG for crisp typography and filter effects
 * - Performance-optimized: Updates attributes rather than recreating DOM nodes
 */

// ============================================================================
// STATE MANAGEMENT
// ============================================================================
// Central state object that holds all configuration values
const state = {
    // Background settings
    bg: {
        type: 'gradient', // 'solid' or 'gradient'
        color: '#808080', // for solid
        colorA: '#1c1c1c', // for gradient
        colorB: '#d1d1d1',
        angle: 180
    },
    
    // Global label settings
    labels: {
        total: 18,
        fontSize: 11,
        fontWeight: 300 // Light
    },
    
    // Animation
    animation: {
        playing: true
    },
    
    // Rings configuration
    rings: [
        { radiusFactor: 0.30, speed: 0.005, offsetX: -0.05, offsetY: 0 },
        { radiusFactor: 0.65, speed: -0.003, offsetX: 0.30, offsetY: 0 },
        { radiusFactor: 0.95, speed: 0.002, offsetX: 0, offsetY: 0 }
    ],
    
    // Emboss settings
    emboss: {
        mode: 'subtle', // 'none', 'subtle', 'strong'
        intensity: 0.12
    },
    
    // Export settings
    exportPreset: '2160x2700',
    
    // Color settings
    circleColor: '#c2c2c2',
    textColor: '#d6d6d6',

    // Circle stroke settings
    circleStrokeWidth: 1,

    // Label position: 'outline' or 'inside'
    labelPosition: 'inside',
    
    // Motion preset: 'orbit' | 'offset-path' | 'nested-orbit' | 'nested-orbit-grow'
    motionPreset: 'orbit'
};

// ============================================================================
// PATTERN FILL STATE
// ============================================================================
const patternState = {
    enabled: false,
    dotSize: 2,
    dotSpacing: 8,
    dotOpacity: 0.4,
    style: 'flat',      // 'flat' | 'numbers-only'
    dotColor: '#ffffff' // new
};

// ============================================================================
// DEFAULT STATE (for Reset functionality)
// ============================================================================
// Create deep copies of initial state after all state objects are defined
const DEFAULT_STATE = JSON.parse(JSON.stringify(state));
const DEFAULT_PATTERN_STATE = JSON.parse(JSON.stringify(patternState));


// ============================================================================
// RENDERING STATE
// ============================================================================
// SVG element and computed dimensions
let svg = null;
let svgSize = 0;
let cx = 0;  // Center X coordinate
let cy = 0;  // Center Y coordinate
let maxRadius = 0;  // Maximum radius for rings (90% of half SVG size)

// ============================================================================
// DATA STRUCTURES
// ============================================================================
// Rings: { radiusFactor, radiusPx, rotation, speed, circleElement }
//   - radiusFactor: 0-1, determines radius as fraction of maxRadius
//   - radiusPx: computed pixel radius
//   - rotation: current rotation angle in radians
//   - speed: rotation speed in radians per frame
//   - circleElement: SVG <circle> element
let rings = [];

// Labels: { baseAngle, ringIndex, currentAngle, value, textElement }
//   - baseAngle: starting angle (0-2π) used as fixed offset
//   - ringIndex: index of parent ring in rings array
//   - currentAngle: baseAngle + ring.rotation (updated each frame)
//   - value: integer shown (1..N, reassigned based on angular position)
//   - textElement: SVG <text> element
let labels = [];

// ============================================================================
// ANIMATION STATE
// ============================================================================
let animationId = null;  // requestAnimationFrame ID
let lastTimestamp = 0;   // For optional time-based animation
let startTime = performance.now();  // Start time for normalized loop calculation

// When true, animate() is being driven by the PNG export pipeline and
// must NOT schedule requestAnimationFrame recursively.
let isExportingSequence = false;

// Single reusable canvas/context for exports to avoid reallocations per frame
let exportCanvas = null;
let exportCanvasCtx = null;

// Alignment ("moment of alignment") configuration
const ALIGN_INTERVAL_MS = 4000;  // how often to trigger alignment
const ALIGN_DURATION_MS = 800;   // how long the snap-to-alignment takes (longer, smoother)
const PRE_ALIGN_DURATION_MS = 200;  // pre-alignment slowdown duration
const ALIGN_STROKE_BOOST = 0.4;  // stroke width increase during alignment
const ALIGN_EXTRA_TURNS = 0.35;  // number of extra full rotations during alignment (~1/3 of a full turn)

// Export settings
const EXPORT_FPS = 60; // <-- set 60 fps for export

// Initial offset state (captured after rings are created)
let initialOffsetState = null;

// OFFSET PATH – smoother, slower, more elegant pacing

// Time spent MOVING between positions
// Previously ~0.9 — now slower and smoother
const OFFSET_MOVE_DURATION = 1.25;   // seconds

// Time spent HOLDING when reaching each position
// Previously 0.5 — now longer, more meditative
const OFFSET_HOLD_DURATION = 1.0;    // seconds

// Duration of an entire A→B or B→C or C→A step
const OFFSET_SEGMENT_DURATION = OFFSET_MOVE_DURATION + OFFSET_HOLD_DURATION;

// Three total segments (A→B, B→C, C→A)
const OFFSET_PATH_SEGMENTS = 3;

// Total cycle length for one full loop
const OFFSET_PATH_CYCLE = OFFSET_SEGMENT_DURATION * OFFSET_PATH_SEGMENTS;
let motion2StartTime = 0;

// Motion 3: nested orbit
let nestedOrbitStartTime = 0;

// Orbit speeds for the middle and inner centers (radians per ms)
// Slightly faster nested orbit (clean, no jitter)
const NESTED_ORBIT_MIDDLE_SPEED = 0.00045;
const NESTED_ORBIT_INNER_SPEED  = -0.00070;
const NESTED_ORBIT_SPEED_FACTOR = 1.25; // Speed multiplier for nested orbit

// Motion 4: nested orbit + label growth
const MOTION4_MIN_LABELS = 6;
const MOTION4_MAX_LABELS = 35;
const MOTION4_LABEL_CYCLE_MS = 10000; // ~10s for a slow, calm cycle
let motion4StartTime = 0;

// Alignment state
const alignmentState = {
    lastAlignTime: 0,
    active: false,
    startTime: 0,
    startRotations: [],
    targetRotations: [],
    doPreAlign: false,
    preAlignStart: 0
};

// ============================================================================
// ALIGNMENT HELPERS
// ============================================================================
/**
 * Simple easing for smooth alignment motion
 * t in [0, 1]
 */
function easeOutCubic(t) {
    return 1 - Math.pow(1 - t, 3);
}

/**
 * Ease in-out cubic for smoother, more graceful alignment
 * t in [0, 1]
 */
function easeInOutCubic(t) {
    return t < 0.5
        ? 4 * t * t * t
        : 1 - Math.pow(-2 * t + 2, 3) / 2;
}

/**
 * Sharper, snappier easy-ease curve.
 * Much slower start, faster mid, slower end.
 * Produces a more "designed" movement with more punch.
 */
function easeInOutSnappy(t) {
    // t in [0,1]
    // Sharper variant of easeInOutCubic with more punch
    return t < 0.5
        ? 8 * t * t * t        // stronger ease-in
        : 1 - Math.pow(-2 * t + 2, 4) / 2;  // stronger ease-out
}

/**
 * Keyframes for Offset path: initial -> pos1 -> pos2 -> pos3 -> back to initial
 */
function getOffsetPathKeyframes() {
    // Get base offsets from initial state or fallback
    let baseOffsets;
    if (!initialOffsetState || initialOffsetState.length < 2) {
        // Fallback if initial offsets not captured yet
        baseOffsets = [
            { x: -0.05, y: 0.00 }, // ring 1
            { x: 0.30, y: 0.00 }   // ring 2
        ];
    } else {
        baseOffsets = [
            { x: initialOffsetState[0].x, y: initialOffsetState[0].y }, // ring 1
            { x: initialOffsetState[1].x, y: initialOffsetState[1].y }  // ring 2
        ];
    }
    
    // Three keyframes: A (base) → B (first offset) → C (second offset) → A (loop)
    return [
        // Step 0: A = base (initial offsets)
        {
            ring1: { x: baseOffsets[0].x, y: baseOffsets[0].y },
            ring2: { x: baseOffsets[1].x, y: baseOffsets[1].y }
        },
        // Step 1: B (first offset position)
        {
            ring1: { x: -0.42, y: 0.50 },
            ring2: { x: -0.21, y: 0.22 }
        },
        // Step 2: C (second offset position)
        {
            ring1: { x: -0.41, y: -0.50 },
            ring2: { x: -0.18, y: -0.24 }
        }
        // Note: We loop back to A (step 0) by wrapping the segment index
    ];
}

function easeInOutQuad(t) {
    return t < 0.5 ? 2 * t * t : -1 + (4 - 2 * t) * t;
}

function updateOffsetPathMotion(elapsedSeconds) {
    const offsetPathKeyframes = getOffsetPathKeyframes();
    const cycleT = (elapsedSeconds % OFFSET_PATH_CYCLE) / OFFSET_PATH_CYCLE;
    
    // Map into segment space
    const segmentFloat = cycleT * OFFSET_PATH_SEGMENTS;
    const segmentIndex = Math.floor(segmentFloat);        // 0, 1, 2
    const tInSegment = (segmentFloat - segmentIndex) * OFFSET_SEGMENT_DURATION;
    
    // Which keyframes we're moving between
    const startIndex = segmentIndex;
    const endIndex = (segmentIndex + 1) % offsetPathKeyframes.length;
    
    const start = offsetPathKeyframes[startIndex];
    const end = offsetPathKeyframes[endIndex];
    
    let interpT;
    
    if (tInSegment <= OFFSET_MOVE_DURATION) {
        // Moving phase
        const normalized = tInSegment / OFFSET_MOVE_DURATION;       // 0 → 1
        interpT = easeInOutQuad(normalized);
    } else {
        // Hold phase – stay at end position
        interpT = 1;
    }
    
    // Ring 1 (index 0)
    if (rings[0]) {
        rings[0].offsetX = start.ring1.x + (end.ring1.x - start.ring1.x) * interpT;
        rings[0].offsetY = start.ring1.y + (end.ring1.y - start.ring1.y) * interpT;
        rings[0].baseOffsetX = rings[0].offsetX;
        rings[0].baseOffsetY = rings[0].offsetY;
    }
    
    // Ring 2 (index 1)
    if (rings[1]) {
        rings[1].offsetX = start.ring2.x + (end.ring2.x - start.ring2.x) * interpT;
        rings[1].offsetY = start.ring2.y + (end.ring2.y - start.ring2.y) * interpT;
        rings[1].baseOffsetX = rings[1].offsetX;
        rings[1].baseOffsetY = rings[1].offsetY;
    }
    
    // Update circle center positions
    rings.forEach(ring => {
        updateRingPositionAndRadius(ring);
    });
}

/**
 * Helper function to apply total labels count
 * Updates state and regenerates labels
 */
function applyTotalLabels(newCount) {
    const clamped = Math.max(1, Math.min(200, Math.round(newCount))); // safe range
    if (clamped === state.labels.total) return;
    
    state.labels.total = clamped;
    
    // Update UI if elements exist
    const totalLabelsInput = document.getElementById('total-labels');
    const totalLabelsValue = document.getElementById('total-labels-value');
    if (totalLabelsInput) totalLabelsInput.value = state.labels.total;
    if (totalLabelsValue) totalLabelsValue.textContent = state.labels.total;
    
    // Regenerate labels
    regenerateLabels();
}

/**
 * Apply nested orbit offsets for Motion 3 and Motion 4
 * Outer ring stays centered, middle orbits inside outer, inner orbits inside middle
 */
function applyNestedOrbitOffsets(timestamp) {
    if (!nestedOrbitStartTime) nestedOrbitStartTime = timestamp;
    
    const elapsed = timestamp - nestedOrbitStartTime;
    
    if (rings.length >= 3) {
        const inner  = rings[0];
        const middle = rings[1];
        const outer  = rings[2];
        
        const dMiddle = Math.max(outer.radiusFactor - middle.radiusFactor, 0);
        const dInner  = Math.max(middle.radiusFactor - inner.radiusFactor, 0);
        
        const angleMiddle = elapsed * NESTED_ORBIT_MIDDLE_SPEED * NESTED_ORBIT_SPEED_FACTOR;
        const angleInner  = elapsed * NESTED_ORBIT_INNER_SPEED * NESTED_ORBIT_SPEED_FACTOR;
        
        outer.offsetX = 0;
        outer.offsetY = 0;
        
        middle.offsetX = Math.cos(angleMiddle) * dMiddle;
        middle.offsetY = Math.sin(angleMiddle) * dMiddle;
        
        const innerLocalX = Math.cos(angleInner) * dInner;
        const innerLocalY = Math.sin(angleInner) * dInner;
        
        inner.offsetX = middle.offsetX + innerLocalX;
        inner.offsetY = middle.offsetY + innerLocalY;
        
        // Update circle center positions (blend with image targets if enabled)
        rings.forEach(ring => {
            // Store motion offsets as base for blending
            ring.baseOffsetX = ring.offsetX;
            ring.baseOffsetY = ring.offsetY;
            updateRingPositionAndRadius(ring);
        });
    } else {
        // Fallback: if fewer than 3 rings, just use base offsets
        rings.forEach(ring => {
            ring.offsetX = ring.baseOffsetX;
            ring.offsetY = ring.baseOffsetY;
            updateRingPositionAndRadius(ring);
        });
    }
}


/**
 * Start a new alignment event, capturing current and target rotations
 */
function startAlignment(now) {
    alignmentState.active = true;
    alignmentState.startTime = now;
    alignmentState.startRotations = rings.map(r => r.rotation);
    
    // Compute target rotations with extra turns for more substantial movement
    alignmentState.targetRotations = rings.map((ring, i) => {
        const baseTarget = 0; // aligned state (clean "spoke" moment)
        const current = ring.rotation;
        
        // Normalize difference to [-PI, PI] to find the shortest path
        let delta = baseTarget - current;
        delta = ((delta + Math.PI) % (2 * Math.PI)) - Math.PI;
        
        // Decide spin direction based on the shorter path sign
        const direction = delta >= 0 ? 1 : -1;
        
        // Add extra full turns in that direction
        const extra = ALIGN_EXTRA_TURNS * 2 * Math.PI * direction;
        
        // Final target is baseTarget plus extra full turns
        return baseTarget + extra;
    });
}

// ============================================================================
// INITIALIZATION
// ============================================================================
/**
 * Initialize the application
 * Sets up SVG, filters, controls, and starts the animation loop
 */
// Cache references to emboss filter elements (set after filters are created)
let embossSubtleLight = null;
let embossSubtleShadow = null;
let embossStrongLight = null;
let embossStrongShadow = null;


function init() {
    svg = document.getElementById('scene');
    setupEmbossFilters();
    
    // Cache references to filter elements for lighting updates
    embossSubtleLight = document.getElementById('emboss-subtle-light');
    embossSubtleShadow = document.getElementById('emboss-subtle-shadow');
    embossStrongLight = document.getElementById('emboss-strong-light');
    embossStrongShadow = document.getElementById('emboss-strong-shadow');
    
    setupPatternFill();
    setupControls();
    handleResize();
    window.addEventListener('resize', handleResize);
    
    // Ensure all text elements have font-family for export
    document.querySelectorAll('#scene text').forEach(t => {
        t.setAttribute('font-family', 'system-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif');
    });
    
    startAnimation();
    
    // Info overlay toggle
    const infoTrigger = document.getElementById('infoLink');
    const infoOverlay = document.getElementById('infoOverlay');
    
    if (infoTrigger && infoOverlay) {
        infoTrigger.addEventListener('click', () => {
            infoOverlay.classList.add('visible');
        });
        
        infoOverlay.addEventListener('click', () => {
            infoOverlay.classList.remove('visible');
        });
    }
    
    // Panel toggle accordion behavior
    document.querySelectorAll('.panel-toggle').forEach(button => {
        button.addEventListener('click', () => {
            const key = button.getAttribute('data-panel');
            const content = document.querySelector(`.panel-content[data-panel-content="${key}"]`);
            if (!content) return;
            content.classList.toggle('open');
        });
    });
    
    // Close all panels by default on page load
    document.querySelectorAll('.panel-content').forEach(content => {
        content.classList.remove('open');
    });
    
    // Open the Presets panel
    const presetsHeader = document.getElementById('presets-header');
    const presetsContent = document.getElementById('presets-content');
    if (presetsHeader && presetsContent) {
        presetsContent.classList.add('open');
    }
    
    // Also open the Motion panel on load
    const motionContent = document.querySelector('.panel-content[data-panel-content="motion"]');
    if (motionContent) {
        motionContent.classList.add('open');
    }
    
    // Wire up preset buttons
    document.querySelectorAll('.preset-button').forEach(btn => {
        btn.addEventListener('click', () => {
            const id = btn.dataset.preset;
            if (id === 'RESET') {
                resetToDefault();
            } else {
                applyPreset(id);
            }
        });
    });
}

/**
 * Create pattern fill definition in SVG defs
 */
let dotPattern = null;
let dotCircle = null;
let coneMask = null;
let coneGradient = null;

function setupPatternFill() {
    // Get or create defs element
    let defs = svg.querySelector('defs');
    if (!defs) {
        defs = document.createElementNS('http://www.w3.org/2000/svg', 'defs');
        svg.appendChild(defs);
    }
    
    // Create pattern element
    dotPattern = document.createElementNS('http://www.w3.org/2000/svg', 'pattern');
    dotPattern.setAttribute('id', 'dotPattern');
    dotPattern.setAttribute('patternUnits', 'userSpaceOnUse');
    dotPattern.setAttribute('width', patternState.dotSpacing);
    dotPattern.setAttribute('height', patternState.dotSpacing);
    
    // Create circle element for the dot
    dotCircle = document.createElementNS('http://www.w3.org/2000/svg', 'circle');
    dotCircle.setAttribute('cx', patternState.dotSpacing / 2);
    dotCircle.setAttribute('cy', patternState.dotSpacing / 2);
    dotCircle.setAttribute('r', patternState.dotSize / 2);
    dotCircle.setAttribute('fill', patternState.dotColor);
    dotCircle.setAttribute('fill-opacity', patternState.dotOpacity);
    
    dotPattern.appendChild(dotCircle);
    defs.appendChild(dotPattern);
    
    // Create linear gradient for cone fade (left → right)
    const SVG_NS = 'http://www.w3.org/2000/svg';
    coneGradient = document.createElementNS(SVG_NS, 'linearGradient');
    coneGradient.setAttribute('id', 'coneFade');
    coneGradient.setAttribute('x1', '0%');
    coneGradient.setAttribute('y1', '0%');
    coneGradient.setAttribute('x2', '100%');
    coneGradient.setAttribute('y2', '0%');
    
    const stop1 = document.createElementNS(SVG_NS, 'stop');
    stop1.setAttribute('offset', '0%');
    stop1.setAttribute('stop-color', '#ffffff');
    stop1.setAttribute('stop-opacity', '1');
    
    const stop2 = document.createElementNS(SVG_NS, 'stop');
    stop2.setAttribute('offset', '100%');
    stop2.setAttribute('stop-color', '#ffffff');
    stop2.setAttribute('stop-opacity', '0');
    
    coneGradient.appendChild(stop1);
    coneGradient.appendChild(stop2);
    defs.appendChild(coneGradient);
    
    // Mask that uses this gradient
    coneMask = document.createElementNS(SVG_NS, 'mask');
    coneMask.setAttribute('id', 'coneMask');
    coneMask.setAttribute('maskUnits', 'objectBoundingBox');
    
    const maskRect = document.createElementNS(SVG_NS, 'rect');
    maskRect.setAttribute('x', '0');
    maskRect.setAttribute('y', '0');
    maskRect.setAttribute('width', '1');
    maskRect.setAttribute('height', '1');
    maskRect.setAttribute('fill', 'url(#coneFade)');
    
    coneMask.appendChild(maskRect);
    defs.appendChild(coneMask);
    
    // Update pattern initially
    updateDotPattern();
}

/**
 * Update dot pattern based on current state
 */
function updateDotPattern() {
    if (!dotPattern || !dotCircle) return;
    
    const spacing = patternState.dotSpacing;
    const r = patternState.dotSize / 2;
    
    dotPattern.setAttribute('width', spacing);
    dotPattern.setAttribute('height', spacing);
    dotCircle.setAttribute('cx', spacing / 2);
    dotCircle.setAttribute('cy', spacing / 2);
    dotCircle.setAttribute('r', r);
    dotCircle.setAttribute('fill', patternState.dotColor);
    dotCircle.setAttribute('fill-opacity', patternState.dotOpacity);
    
    // If you still have pattern styles, keep or remove this as needed:
    if (patternState.style === 'flat' || !patternState.style) {
        dotPattern.removeAttribute('patternTransform');
    }
}

// ============================================================================
// SVG FILTER SETUP
// ============================================================================
/**
 * Create emboss filters in SVG <defs>
 * Uses feDropShadow to create a subtle bevel effect
 * - Subtle: lighter shadows for gentle emboss
 * - Strong: darker shadows for pronounced emboss
 */
function setupEmbossFilters() {
    const defs = document.createElementNS('http://www.w3.org/2000/svg', 'defs');
    
    // Subtle emboss filter
    const subtleFilter = document.createElementNS('http://www.w3.org/2000/svg', 'filter');
    subtleFilter.setAttribute('id', 'emboss-subtle');
    
    const subtleShadow1 = document.createElementNS('http://www.w3.org/2000/svg', 'feDropShadow');
    subtleShadow1.setAttribute('id', 'emboss-subtle-light');
    subtleShadow1.setAttribute('dx', '0.7');
    subtleShadow1.setAttribute('dy', '0.7');
    subtleShadow1.setAttribute('stdDeviation', '0.7');
    subtleShadow1.setAttribute('flood-opacity', '0.25');
    
    const subtleShadow2 = document.createElementNS('http://www.w3.org/2000/svg', 'feDropShadow');
    subtleShadow2.setAttribute('id', 'emboss-subtle-shadow');
    subtleShadow2.setAttribute('dx', '-0.7');
    subtleShadow2.setAttribute('dy', '-0.7');
    subtleShadow2.setAttribute('stdDeviation', '0.7');
    subtleShadow2.setAttribute('flood-opacity', '0.6');
    
    subtleFilter.appendChild(subtleShadow1);
    subtleFilter.appendChild(subtleShadow2);
    
    // Strong emboss filter
    const strongFilter = document.createElementNS('http://www.w3.org/2000/svg', 'filter');
    strongFilter.setAttribute('id', 'emboss-strong');
    
    const strongShadow1 = document.createElementNS('http://www.w3.org/2000/svg', 'feDropShadow');
    strongShadow1.setAttribute('id', 'emboss-strong-light');
    strongShadow1.setAttribute('dx', '1.5');
    strongShadow1.setAttribute('dy', '1.5');
    strongShadow1.setAttribute('stdDeviation', '1.5');
    strongShadow1.setAttribute('flood-opacity', '0.35');
    
    const strongShadow2 = document.createElementNS('http://www.w3.org/2000/svg', 'feDropShadow');
    strongShadow2.setAttribute('id', 'emboss-strong-shadow');
    strongShadow2.setAttribute('dx', '-1.5');
    strongShadow2.setAttribute('dy', '-1.5');
    strongShadow2.setAttribute('stdDeviation', '1.5');
    strongShadow2.setAttribute('flood-opacity', '0.8');
    
    strongFilter.appendChild(strongShadow1);
    strongFilter.appendChild(strongShadow2);
    
    defs.appendChild(subtleFilter);
    defs.appendChild(strongFilter);
    svg.appendChild(defs);
    
    // Create background image element (sits behind circles and labels)
    const backgroundImage = document.createElementNS('http://www.w3.org/2000/svg', 'image');
    backgroundImage.setAttribute('id', 'backgroundImage');
    backgroundImage.setAttribute('x', '0');
    backgroundImage.setAttribute('y', '0');
    backgroundImage.setAttribute('width', '100%');
    backgroundImage.setAttribute('height', '100%');
    backgroundImage.setAttribute('preserveAspectRatio', 'xMidYMid slice');
    backgroundImage.setAttribute('visibility', 'hidden');
    // Insert after defs, before circles (so image sits behind everything)
    if (defs.nextSibling) {
        svg.insertBefore(backgroundImage, defs.nextSibling);
    } else {
        svg.appendChild(backgroundImage);
    }
    
    // Create trackers layer (after image, before circles/labels)
    const trackersLayer = document.createElementNS('http://www.w3.org/2000/svg', 'g');
    trackersLayer.setAttribute('id', 'imageTrackersLayer');
    trackersLayer.setAttribute('visibility', 'hidden');
    if (backgroundImage.nextSibling) {
        svg.insertBefore(trackersLayer, backgroundImage.nextSibling);
    } else {
        svg.appendChild(trackersLayer);
    }
}

// ============================================================================
// UI BINDING
// ============================================================================
/**
 * Wire up all control panel inputs to state and update functions
 * Each control updates the state object and triggers appropriate visual updates
 */
/**
 * Wire hex mirror for color inputs - ensures text field always shows hex value
 */
function wireHexMirror(colorInputId, hexInputId) {
    const colorEl = document.getElementById(colorInputId);
    const hexEl = document.getElementById(hexInputId);
    if (!colorEl || !hexEl) return;
    
    // Initialize from current color value (#rrggbb)
    hexEl.value = colorEl.value.toLowerCase();
    
    colorEl.addEventListener('input', () => {
        hexEl.value = colorEl.value.toLowerCase();
    });
    
    hexEl.addEventListener('change', () => {
        let v = hexEl.value.trim();
        if (!v.startsWith('#')) v = '#' + v;
        if (/^#([0-9a-fA-F]{3}|[0-9a-fA-F]{6})$/.test(v)) {
            colorEl.value = v;
            hexEl.value = v.toLowerCase();
            // Trigger change event on color input to update state
            colorEl.dispatchEvent(new Event('input'));
        } else {
            // revert invalid input
            hexEl.value = colorEl.value.toLowerCase();
        }
    });
}

function setupControls() {
    // Background type
    const bgTypeSelect = document.getElementById('bg-type');
    bgTypeSelect.value = state.bg.type;
    bgTypeSelect.addEventListener('change', (e) => {
        state.bg.type = e.target.value;
        updateBackgroundVisibility();
        applyBackground();
    });
    
    // Background color (solid) - picker
    const bgSolidPicker = document.getElementById('bg-color');
    const bgSolidHex = document.getElementById('bg-color-hex');
    bgSolidPicker.value = state.bg.color;
    bgSolidHex.value = state.bg.color;
    bgSolidPicker.addEventListener('input', () => {
        state.bg.color = bgSolidPicker.value;
        bgSolidHex.value = state.bg.color;
        applyBackground();
    });
    bgSolidHex.addEventListener('change', () => {
        const hex = normalizeHex(bgSolidHex.value);
        if (!hex) {
            bgSolidHex.value = state.bg.color;
            return;
        }
        state.bg.color = hex;
        bgSolidPicker.value = hex;
        applyBackground();
    });
    
    // Gradient controls - Color A
    const bgGradAPicker = document.getElementById('bg-color-a');
    const bgGradAHex = document.getElementById('bg-color-a-hex');
    bgGradAPicker.value = state.bg.colorA;
    bgGradAHex.value = state.bg.colorA;
    bgGradAPicker.addEventListener('input', () => {
        state.bg.colorA = bgGradAPicker.value;
        bgGradAHex.value = state.bg.colorA;
        applyBackground();
    });
    bgGradAHex.addEventListener('change', () => {
        const hex = normalizeHex(bgGradAHex.value);
        if (!hex) {
            bgGradAHex.value = state.bg.colorA;
            return;
        }
        state.bg.colorA = hex;
        bgGradAPicker.value = hex;
        applyBackground();
    });
    
    // Gradient controls - Color B
    const bgGradBPicker = document.getElementById('bg-color-b');
    const bgGradBHex = document.getElementById('bg-color-b-hex');
    bgGradBPicker.value = state.bg.colorB;
    bgGradBHex.value = state.bg.colorB;
    bgGradBPicker.addEventListener('input', () => {
        state.bg.colorB = bgGradBPicker.value;
        bgGradBHex.value = state.bg.colorB;
        applyBackground();
    });
    bgGradBHex.addEventListener('change', () => {
        const hex = normalizeHex(bgGradBHex.value);
        if (!hex) {
            bgGradBHex.value = state.bg.colorB;
            return;
        }
        state.bg.colorB = hex;
        bgGradBPicker.value = hex;
        applyBackground();
    });
    
    const bgAngleInput = document.getElementById('bg-angle');
    const bgAngleValue = document.getElementById('bg-angle-value');
    bgAngleInput.value = state.bg.angle;
    bgAngleValue.textContent = `${state.bg.angle}°`;
    bgAngleInput.addEventListener('input', (e) => {
        const angle = parseInt(e.target.value);
        state.bg.angle = angle;
        bgAngleValue.textContent = `${angle}°`;
        applyBackground();
    });
    
    // Circle color controls
    const circleColorPicker = document.getElementById('circleColorPicker');
    const circleColorHex = document.getElementById('circleColorHex');
    circleColorPicker.value = state.circleColor;
    circleColorHex.value = state.circleColor;
    circleColorPicker.addEventListener('input', () => {
        state.circleColor = circleColorPicker.value;
        circleColorHex.value = state.circleColor;
        updateCircleColors();
    });
    circleColorHex.addEventListener('change', () => {
        const hex = normalizeHex(circleColorHex.value);
        if (!hex) {
            circleColorHex.value = state.circleColor;
            return;
        }
        state.circleColor = hex;
        circleColorPicker.value = hex;
        updateCircleColors();
    });
    
    // Text color controls
    const textColorPicker = document.getElementById('textColorPicker');
    const textColorHex = document.getElementById('textColorHex');
    textColorPicker.value = state.textColor;
    textColorHex.value = state.textColor;
    textColorPicker.addEventListener('input', () => {
        state.textColor = textColorPicker.value;
        textColorHex.value = state.textColor;
        updateTextColors();
    });
    textColorHex.addEventListener('change', () => {
        const hex = normalizeHex(textColorHex.value);
        if (!hex) {
            textColorHex.value = state.textColor;
            return;
        }
        state.textColor = hex;
        textColorPicker.value = hex;
        updateTextColors();
    });
    
    // Label position buttons
    const labelPosOutlineBtn = document.getElementById('labelPosOutline');
    const labelPosInsideBtn = document.getElementById('labelPosInside');

    function updateLabelPositionButtons() {
        if (!labelPosOutlineBtn || !labelPosInsideBtn) return;
        const activeClass = 'active-button';
        labelPosOutlineBtn.classList.toggle(activeClass, state.labelPosition === 'outline');
        labelPosInsideBtn.classList.toggle(activeClass, state.labelPosition === 'inside');
    }

    if (labelPosOutlineBtn && labelPosInsideBtn) {
        updateLabelPositionButtons();

        labelPosOutlineBtn.addEventListener('click', () => {
            state.labelPosition = 'outline';
            updateLabelPositionButtons();
            updateLabelPositions();
        });

        labelPosInsideBtn.addEventListener('click', () => {
            state.labelPosition = 'inside';
            updateLabelPositionButtons();
            updateLabelPositions();
        });
    }

    // Motion preset buttons
    const motionPresetOrbitBtn = document.getElementById('motionPresetOrbit');
    const motionPresetOffsetPathBtn = document.getElementById('motionPresetOffsetPath');
    const motionPresetNestedOrbitBtn = document.getElementById('motionPresetNestedOrbit');
    const motionPresetNestedOrbitGrowBtn = document.getElementById('motionPresetNestedOrbitGrow');

    function updateMotionPresetButtons() {
        if (!motionPresetOrbitBtn || !motionPresetOffsetPathBtn || !motionPresetNestedOrbitBtn || !motionPresetNestedOrbitGrowBtn) return;
        const activeClass = 'active-button';
        motionPresetOrbitBtn.classList.toggle(activeClass, state.motionPreset === 'orbit');
        motionPresetOffsetPathBtn.classList.toggle(activeClass, state.motionPreset === 'offset-path');
        motionPresetNestedOrbitBtn.classList.toggle(activeClass, state.motionPreset === 'nested-orbit');
        motionPresetNestedOrbitGrowBtn.classList.toggle(activeClass, state.motionPreset === 'nested-orbit-grow');
    }

    if (motionPresetOrbitBtn && motionPresetOffsetPathBtn && motionPresetNestedOrbitBtn && motionPresetNestedOrbitGrowBtn) {
        updateMotionPresetButtons();

        motionPresetOrbitBtn.addEventListener('click', () => {
            state.motionPreset = 'orbit';
            updateMotionPresetButtons();
        });

        motionPresetOffsetPathBtn.addEventListener('click', () => {
            state.motionPreset = 'offset-path';
            updateMotionPresetButtons();
            motion2StartTime = 0; // reset animation phase
            // Ensure initial offsets are captured
            if (initialOffsetState === null && state.rings.length >= 2) {
                initialOffsetState = [
                    { x: state.rings[0].offsetX, y: state.rings[0].offsetY },
                    { x: state.rings[1].offsetX, y: state.rings[1].offsetY }
                ];
            }
            
            // Reset alignment state
            if (alignmentState) {
                alignmentState.active = false;
                alignmentState.doPreAlign = false;
            }
        });

        motionPresetNestedOrbitBtn.addEventListener('click', () => {
            state.motionPreset = 'nested-orbit';
            updateMotionPresetButtons();
            nestedOrbitStartTime = 0;
            motion4StartTime = 0;
            
            // Reset alignment state
            if (alignmentState) {
                alignmentState.active = false;
                alignmentState.doPreAlign = false;
            }
        });

        motionPresetNestedOrbitGrowBtn.addEventListener('click', () => {
            state.motionPreset = 'nested-orbit-grow';
            updateMotionPresetButtons();
            nestedOrbitStartTime = 0;
            motion4StartTime = 0;
            
            // Reset alignment state
            if (alignmentState) {
                alignmentState.active = false;
                alignmentState.doPreAlign = false;
            }
        });
    }

    // Circle stroke width
    const circleStrokeWidthInput = document.getElementById('circleStrokeWidth');
    const circleStrokeWidthValue = document.getElementById('circleStrokeWidth-value');
    if (circleStrokeWidthInput && circleStrokeWidthValue) {
        circleStrokeWidthInput.value = String(state.circleStrokeWidth);
        circleStrokeWidthValue.textContent = String(state.circleStrokeWidth);
        circleStrokeWidthInput.addEventListener('input', () => {
            const width = parseFloat(circleStrokeWidthInput.value) || 1.5;
            state.circleStrokeWidth = Math.max(0.5, Math.min(6, width));
            circleStrokeWidthValue.textContent = String(state.circleStrokeWidth);
            updateCircleStrokeWidth();
        });
    }

    // Total labels
    const totalLabelsInput = document.getElementById('total-labels');
    const totalLabelsValue = document.getElementById('total-labels-value');
    totalLabelsInput.value = state.labels.total;
    totalLabelsValue.textContent = state.labels.total;
    totalLabelsInput.addEventListener('input', (e) => {
        const value = parseInt(e.target.value, 10) || 1;
        applyTotalLabels(value);
    });
    
    // Font size
    const fontSizeInput = document.getElementById('font-size');
    const fontSizeValue = document.getElementById('font-size-value');
    fontSizeInput.value = state.labels.fontSize;
    fontSizeValue.textContent = `${state.labels.fontSize}px`;
    fontSizeInput.addEventListener('input', (e) => {
        const size = Math.max(10, Math.min(32, parseInt(e.target.value) || 16));
        state.labels.fontSize = size;
        fontSizeValue.textContent = `${size}px`;
        updateLabelStyles();
    });
    
    // Font weight
    const fontWeightSelect = document.getElementById('font-weight');
    if (fontWeightSelect) {
        fontWeightSelect.value = String(state.labels.fontWeight);
        fontWeightSelect.addEventListener('change', (e) => {
            state.labels.fontWeight = parseInt(e.target.value, 10) || 400;
            updateLabelStyles();
        });
    }
    
    // Animation toggle
    document.getElementById('animation-toggle').addEventListener('click', () => {
        state.animation.playing = !state.animation.playing;
        document.getElementById('animation-toggle').textContent = 
            state.animation.playing ? 'Pause' : 'Play';
    });
    
    // Ring count
    const ringCountInput = document.getElementById('ring-count');
    const ringCountValue = document.getElementById('ring-count-value');
    ringCountInput.value = state.rings.length;
    ringCountValue.textContent = state.rings.length;
    ringCountInput.addEventListener('input', (e) => {
        const count = Math.max(1, Math.min(5, parseInt(e.target.value) || 1));
        // If changing from default 3, use dynamic defaults
        if (count !== 3 || state.rings.length !== 3) {
            state.rings = [];
            for (let i = 0; i < count; i++) {
                const defaultRadius = 0.3 + (i / count) * 0.65;
                state.rings.push({
                    radiusFactor: defaultRadius,
                    speed: (i % 2 === 0 ? 1 : -1) * (0.002 + i * 0.001),
                    offsetX: 0,
                    offsetY: 0
                });
            }
        }
        ringCountValue.textContent = count;
        regenerateRings();
        regenerateLabels();
        generateRingControls();
    });
    
    // Emboss mode
    const embossModeSelect = document.getElementById('emboss-mode');
    embossModeSelect.value = state.emboss.mode;
    embossModeSelect.addEventListener('change', (e) => {
        state.emboss.mode = e.target.value;
        updateEmbossVisibility();
        applyEmbossSettings();
    });
    
    // Emboss intensity
    const embossIntensityInput = document.getElementById('emboss-intensity');
    const embossIntensityValue = document.getElementById('emboss-intensity-value');
    embossIntensityInput.value = state.emboss.intensity;
    embossIntensityValue.textContent = state.emboss.intensity.toFixed(2);
    embossIntensityInput.addEventListener('input', (e) => {
        const intensity = Math.max(0, Math.min(1, parseFloat(e.target.value) || 0.5));
        state.emboss.intensity = intensity;
        embossIntensityValue.textContent = intensity.toFixed(2);
        applyEmbossSettings();
    });
    
    // Export size
    const exportSizeSelect = document.getElementById('export-size');
    exportSizeSelect.value = state.exportPreset;
    exportSizeSelect.addEventListener('change', (e) => {
        state.exportPreset = e.target.value;
    });
    
    // Export PNG button
    document.getElementById('export-png').addEventListener('click', exportCurrentFrameAsPng);
    
    // Export panel toggle
    const exportPanel = document.querySelector('.export-block');
    const exportToggle = document.getElementById('exportToggle');
    
    if (exportPanel && exportToggle) {
        exportToggle.addEventListener('click', () => {
            exportPanel.classList.toggle('open');
        });
    }
    
    // Wire hex mirrors for all color inputs (ensures text fields always show hex)
    wireHexMirror('bg-color', 'bg-color-hex');
    wireHexMirror('bg-color-a', 'bg-color-a-hex');
    wireHexMirror('bg-color-b', 'bg-color-b-hex');
    wireHexMirror('circleColorPicker', 'circleColorHex');
    wireHexMirror('textColorPicker', 'textColorHex');
    
    // Export sequence button
    document.getElementById('exportSequenceButton').addEventListener('click', exportPngSequence);
    
    // Initialize UI state
    updateBackgroundVisibility();
    updateEmbossVisibility();
    applyBackground();
    generateRingControls();
    
    // Pattern Fill controls
    const patternFillEnabledEl = document.getElementById('patternFillEnabled');
    const patternStyleEl = document.getElementById('patternStyle');
    const dotSizeEl = document.getElementById('dotSize');
    const dotSizeValueEl = document.getElementById('dotSize-value');
    const dotSpacingEl = document.getElementById('dotSpacing');
    const dotSpacingValueEl = document.getElementById('dotSpacing-value');
    const dotOpacityEl = document.getElementById('dotOpacity');
    const dotOpacityValueEl = document.getElementById('dotOpacity-value');
    
    if (patternFillEnabledEl) {
        patternFillEnabledEl.addEventListener('change', () => {
            patternState.enabled = patternFillEnabledEl.value === 'on';
            updatePatternUsage();
        });
    }
    
    if (patternStyleEl) {
        patternStyleEl.value = patternState.style === 'numbers-only' ? 'flat' : patternState.style;
        patternStyleEl.addEventListener('change', () => {
            patternState.style = patternStyleEl.value;
            updateDotPattern();
            updatePatternUsage();
            updatePatternAppearance();
        });
    }
    
    // Numbers only toggle
    const numbersOnlyToggle = document.getElementById('numbers-only-toggle');
    if (numbersOnlyToggle) {
        numbersOnlyToggle.checked = patternState.style === 'numbers-only';
        numbersOnlyToggle.addEventListener('change', () => {
            patternState.style = numbersOnlyToggle.checked ? 'numbers-only' : 'flat';
            if (patternStyleEl) {
                patternStyleEl.value = 'flat';
            }
            updateDotPattern();
            updatePatternUsage();
            updatePatternAppearance();
        });
    }
    
    if (dotSizeEl && dotSizeValueEl) {
        const updateDotSize = () => {
            const v = parseFloat(dotSizeEl.value);
            patternState.dotSize = isNaN(v) ? 2 : v;
            dotSizeValueEl.textContent = patternState.dotSize.toFixed(1);
            updateDotPattern();
            updatePatternUsage();
        };
        dotSizeEl.addEventListener('input', updateDotSize);
        updateDotSize();
    }
    
    if (dotSpacingEl && dotSpacingValueEl) {
        const updateDotSpacing = () => {
            const v = parseFloat(dotSpacingEl.value);
            patternState.dotSpacing = isNaN(v) ? 8 : v;
            dotSpacingValueEl.textContent = Math.round(patternState.dotSpacing);
            updateDotPattern();
            updatePatternUsage();
        };
        dotSpacingEl.addEventListener('input', updateDotSpacing);
        updateDotSpacing();
    }
    
    if (dotOpacityEl && dotOpacityValueEl) {
        const updateDotOpacity = () => {
            const v = parseFloat(dotOpacityEl.value);
            patternState.dotOpacity = isNaN(v) ? 0.4 : v;
            dotOpacityValueEl.textContent = patternState.dotOpacity.toFixed(2);
            updateDotPattern();
            updatePatternUsage();
        };
        dotOpacityEl.addEventListener('input', updateDotOpacity);
        updateDotOpacity();
    }
    
    // Pattern Fill: Dot Color control
    const dotColorInput = document.getElementById('dotColor');
    if (dotColorInput) {
        dotColorInput.value = patternState.dotColor;
        dotColorInput.addEventListener('input', () => {
            patternState.dotColor = dotColorInput.value || '#ffffff';
            updateDotPattern();
        });
    }
}

// ============================================================================
// PRESETS
// ============================================================================
const PRESETS = {
    P1: {
        backgroundMode: 'gradient',
        backgroundA: '#000000',
        backgroundB: '#d1d1d1',
        gradientAngle: 180,
        fontSize: 12,
        fontWeight: 400,  // Regular
        textColor: '#59ff00',
        totalLabels: 15,
        numbersOnly: false,
        circleStrokeWidth: 1.0,
        circleColor: '#a8a8a8',
        numberOfRings: 3,
        patternFillEnabled: true,
        patternStyle: 'flat',
        dotColor: '#000000',
        dotSize: 1.0,
        dotSpacing: 5,
        dotOpacity: 0.40,
        embossMode: 'subtle',
        embossIntensity: 0.12
    },
    P2: {
        backgroundMode: 'solid',
        backgroundSolid: '#dedede',  // Light grey (from image)
        fontSize: 12,
        fontWeight: 300,  // Light
        textColor: '#ffffff',
        totalLabels: 15,
        numbersOnly: false,
        circleStrokeWidth: 0.5,  // Updated from image
        circleColor: '#a8a8a8',
        numberOfRings: 3,
        patternFillEnabled: true,
        patternStyle: 'flat',
        dotColor: '#000000',
        dotSize: 8.0,  // Updated from image
        dotSpacing: 5,
        dotOpacity: 0.40,
        embossMode: 'subtle',
        embossIntensity: 0.12
    },
    P3: {
        backgroundMode: 'solid',
        backgroundSolid: '#000000',  // Black (from image)
        fontSize: 12,
        fontWeight: 300,  // Light
        textColor: '#ffffff',
        totalLabels: 15,
        numbersOnly: false,
        circleStrokeWidth: 0.5,  // Updated from image
        circleColor: '#a8a8a8',
        numberOfRings: 3,
        patternFillEnabled: true,
        patternStyle: 'flat',
        dotColor: '#000000',
        dotSize: 8.0,  // Updated from image
        dotSpacing: 5,
        dotOpacity: 0.40,
        embossMode: 'subtle',
        embossIntensity: 0.12
    },
    P4: {
        backgroundMode: 'solid',
        backgroundSolid: '#1f1f1f',
        fontSize: 12,
        fontWeight: 300,  // Light
        textColor: '#ffffff',
        totalLabels: 15,
        numbersOnly: false,
        circleStrokeWidth: 1.0,
        circleColor: '#a8a8a8',
        numberOfRings: 3,
        patternFillEnabled: true,
        patternStyle: 'flat',
        dotColor: '#000000',
        dotSize: 1.0,
        dotSpacing: 5,
        dotOpacity: 0.40,
        embossMode: 'subtle',
        embossIntensity: 0.12
    },
    P5: {
        backgroundMode: 'solid',
        backgroundSolid: '#b3b3b3',  // Light grey (from image)
        fontSize: 11,
        fontWeight: 300,  // Light
        textColor: '#ffffff',  // White (from image)
        totalLabels: 15,
        numbersOnly: false,
        circleStrokeWidth: 0.5,
        circleColor: '#ffffff',
        numberOfRings: 3,
        patternFillEnabled: true,
        patternStyle: 'flat',
        dotColor: '#ffffff',
        dotSize: 8.0,
        dotSpacing: 4,
        dotOpacity: 0.10,
        embossMode: 'subtle',
        embossIntensity: 0.12
    },
    P6: {
        backgroundMode: 'gradient',
        backgroundA: '#1c1c1c',
        backgroundB: '#d1d1d1',
        gradientAngle: 180,
        fontSize: 11,
        fontWeight: 300,  // Light
        textColor: '#d6d6d6',
        totalLabels: 15,
        numbersOnly: false,
        circleStrokeWidth: 0.5,
        circleColor: '#ffffff',
        numberOfRings: 3,
        patternFillEnabled: true,
        patternStyle: 'flat',
        dotColor: '#ffffff',
        dotSize: 8.0,
        dotSpacing: 4,
        dotOpacity: 0.10,
        embossMode: 'subtle',
        embossIntensity: 0.12
    },
    P7: {
        backgroundMode: 'solid',
        backgroundSolid: '#1f1f1f',
        fontSize: 11,
        fontWeight: 400,  // Regular
        textColor: '#ffc72e',
        totalLabels: 15,
        numbersOnly: false,
        circleStrokeWidth: 0.5,
        circleColor: '#ffffff',
        numberOfRings: 3,
        patternFillEnabled: true,
        patternStyle: 'flat',
        dotColor: '#ffffff',
        dotSize: 8.0,
        dotSpacing: 4,
        dotOpacity: 0.10,
        embossMode: 'subtle',
        embossIntensity: 0.12
    },
    P8: {
        backgroundMode: 'solid',
        backgroundSolid: '#b5b5b5',
        fontSize: 11,
        fontWeight: 400,  // Regular
        textColor: '#000000',
        totalLabels: 15,
        numbersOnly: false,
        circleStrokeWidth: 0.5,
        circleColor: '#ffffff',
        numberOfRings: 3,
        patternFillEnabled: true,
        patternStyle: 'flat',
        dotColor: '#ffffff',
        dotSize: 6.0,
        dotSpacing: 4,
        dotOpacity: 0.10,
        embossMode: 'subtle',
        embossIntensity: 0.12
    },
    P9: {
        backgroundMode: 'solid',
        backgroundSolid: '#0d0d0d',
        fontSize: 11,
        fontWeight: 400,  // Regular
        textColor: '#ffffff',
        totalLabels: 15,
        numbersOnly: true,
        labelPosition: 'outline',
        motionPreset: 'orbit',
        circleStrokeWidth: 0.5,
        circleColor: '#ffffff',
        numberOfRings: 3,
        patternFillEnabled: true,
        dotColor: '#ffffff',
        dotSize: 6.0,
        dotSpacing: 4,
        dotOpacity: 0.10,
        embossMode: 'subtle',
        embossIntensity: 0.12
    }
};

/**
 * Apply a preset configuration to all controls and state
 * @param {string} presetId - The preset ID (e.g., 'P1', 'P2', etc.)
 */
function applyPreset(presetId) {
    const preset = PRESETS[presetId];
    if (!preset) return;

    // Background mode
    if (preset.backgroundMode) {
        const bgTypeSelect = document.getElementById('bg-type');
        if (bgTypeSelect) {
            bgTypeSelect.value = preset.backgroundMode;
            state.bg.type = preset.backgroundMode;
            updateBackgroundVisibility();
        }
    }

    // Background solid color
    if (preset.backgroundSolid) {
        const bgSolidPicker = document.getElementById('bg-color');
        const bgSolidHex = document.getElementById('bg-color-hex');
        if (bgSolidPicker && bgSolidHex) {
            bgSolidPicker.value = preset.backgroundSolid;
            bgSolidHex.value = preset.backgroundSolid;
            state.bg.color = preset.backgroundSolid;
        }
    }

    // Background gradient color A
    if (preset.backgroundA) {
        const bgGradAPicker = document.getElementById('bg-color-a');
        const bgGradAHex = document.getElementById('bg-color-a-hex');
        if (bgGradAPicker && bgGradAHex) {
            bgGradAPicker.value = preset.backgroundA;
            bgGradAHex.value = preset.backgroundA;
            state.bg.colorA = preset.backgroundA;
        }
    }

    // Background gradient color B
    if (preset.backgroundB) {
        const bgGradBPicker = document.getElementById('bg-color-b');
        const bgGradBHex = document.getElementById('bg-color-b-hex');
        if (bgGradBPicker && bgGradBHex) {
            bgGradBPicker.value = preset.backgroundB;
            bgGradBHex.value = preset.backgroundB;
            state.bg.colorB = preset.backgroundB;
        }
    }

    // Gradient angle
    if (typeof preset.gradientAngle === 'number') {
        const bgAngleInput = document.getElementById('bg-angle');
        const bgAngleValue = document.getElementById('bg-angle-value');
        if (bgAngleInput && bgAngleValue) {
            bgAngleInput.value = preset.gradientAngle;
            bgAngleValue.textContent = `${preset.gradientAngle}°`;
            state.bg.angle = preset.gradientAngle;
        }
    }

    // Font size
    if (typeof preset.fontSize === 'number') {
        const fontSizeInput = document.getElementById('font-size');
        const fontSizeValue = document.getElementById('font-size-value');
        if (fontSizeInput && fontSizeValue) {
            fontSizeInput.value = preset.fontSize;
            fontSizeValue.textContent = `${preset.fontSize}px`;
            state.labels.fontSize = preset.fontSize;
            updateLabelStyles();
        }
    }

    // Font weight
    if (typeof preset.fontWeight === 'number') {
        const fontWeightSelect = document.getElementById('font-weight');
        if (fontWeightSelect) {
            fontWeightSelect.value = String(preset.fontWeight);
            state.labels.fontWeight = preset.fontWeight;
            updateLabelStyles();
        }
    }

    // Text color
    if (preset.textColor) {
        const textColorPicker = document.getElementById('textColorPicker');
        const textColorHex = document.getElementById('textColorHex');
        if (textColorPicker && textColorHex) {
            textColorPicker.value = preset.textColor;
            textColorHex.value = preset.textColor;
            state.textColor = preset.textColor;
            updateTextColors();
        }
    }

    // Total labels
    if (typeof preset.totalLabels === 'number') {
        const totalLabelsInput = document.getElementById('total-labels');
        const totalLabelsValue = document.getElementById('total-labels-value');
        if (totalLabelsInput && totalLabelsValue) {
            totalLabelsInput.value = preset.totalLabels;
            totalLabelsValue.textContent = preset.totalLabels;
            applyTotalLabels(preset.totalLabels);
        }
    }

    // Numbers only
    if (typeof preset.numbersOnly === 'boolean') {
        const numbersOnlyToggle = document.getElementById('numbers-only-toggle');
        if (numbersOnlyToggle) {
            numbersOnlyToggle.checked = preset.numbersOnly;
            patternState.style = preset.numbersOnly ? 'numbers-only' : 'flat';
            const patternStyleEl = document.getElementById('patternStyle');
            if (patternStyleEl) {
                patternStyleEl.value = 'flat';
            }
            updateDotPattern();
            updatePatternUsage();
            updatePatternAppearance();
        }
    }

    // Circle stroke width
    if (typeof preset.circleStrokeWidth === 'number') {
        const circleStrokeWidthInput = document.getElementById('circleStrokeWidth');
        const circleStrokeWidthValue = document.getElementById('circleStrokeWidth-value');
        if (circleStrokeWidthInput && circleStrokeWidthValue) {
            circleStrokeWidthInput.value = String(preset.circleStrokeWidth);
            circleStrokeWidthValue.textContent = String(preset.circleStrokeWidth);
            state.circleStrokeWidth = preset.circleStrokeWidth;
            updateCircleStrokeWidth();
        }
    }

    // Circle color
    if (preset.circleColor) {
        const circleColorPicker = document.getElementById('circleColorPicker');
        const circleColorHex = document.getElementById('circleColorHex');
        if (circleColorPicker && circleColorHex) {
            circleColorPicker.value = preset.circleColor;
            circleColorHex.value = preset.circleColor;
            state.circleColor = preset.circleColor;
            updateCircleColors();
        }
    }

    // Number of rings
    if (typeof preset.numberOfRings === 'number') {
        const ringCountInput = document.getElementById('ring-count');
        const ringCountValue = document.getElementById('ring-count-value');
        if (ringCountInput && ringCountValue) {
            ringCountInput.value = preset.numberOfRings;
            ringCountValue.textContent = preset.numberOfRings;
            // Update state.rings array
            if (preset.numberOfRings !== state.rings.length) {
                state.rings = [];
                for (let i = 0; i < preset.numberOfRings; i++) {
                    const defaultRadius = 0.3 + (i / preset.numberOfRings) * 0.65;
                    state.rings.push({
                        radiusFactor: defaultRadius,
                        speed: (i % 2 === 0 ? 1 : -1) * (0.002 + i * 0.001),
                        offsetX: 0,
                        offsetY: 0
                    });
                }
            }
            regenerateRings();
            regenerateLabels();
        }
    }

    // Pattern fill enabled
    if (typeof preset.patternFillEnabled === 'boolean') {
        const patternFillEnabledEl = document.getElementById('patternFillEnabled');
        if (patternFillEnabledEl) {
            patternFillEnabledEl.value = preset.patternFillEnabled ? 'on' : 'off';
            patternState.enabled = preset.patternFillEnabled;
            updatePatternUsage();
        }
    }

    // Pattern style
    if (preset.patternStyle) {
        const patternStyleEl = document.getElementById('patternStyle');
        if (patternStyleEl) {
            patternStyleEl.value = preset.patternStyle;
            patternState.style = preset.patternStyle;
            updateDotPattern();
            updatePatternUsage();
            updatePatternAppearance();
        }
    }

    // Dot color
    if (preset.dotColor) {
        const dotColorInput = document.getElementById('dotColor');
        if (dotColorInput) {
            dotColorInput.value = preset.dotColor;
            patternState.dotColor = preset.dotColor;
            updateDotPattern();
        }
    }

    // Dot size
    if (typeof preset.dotSize === 'number') {
        const dotSizeEl = document.getElementById('dotSize');
        const dotSizeValueEl = document.getElementById('dotSize-value');
        if (dotSizeEl && dotSizeValueEl) {
            dotSizeEl.value = preset.dotSize;
            dotSizeValueEl.textContent = preset.dotSize.toFixed(1);
            patternState.dotSize = preset.dotSize;
            updateDotPattern();
            updatePatternUsage();
        }
    }

    // Dot spacing
    if (typeof preset.dotSpacing === 'number') {
        const dotSpacingEl = document.getElementById('dotSpacing');
        const dotSpacingValueEl = document.getElementById('dotSpacing-value');
        if (dotSpacingEl && dotSpacingValueEl) {
            dotSpacingEl.value = preset.dotSpacing;
            dotSpacingValueEl.textContent = Math.round(preset.dotSpacing);
            patternState.dotSpacing = preset.dotSpacing;
            updateDotPattern();
            updatePatternUsage();
        }
    }

    // Dot opacity
    if (typeof preset.dotOpacity === 'number') {
        const dotOpacityEl = document.getElementById('dotOpacity');
        const dotOpacityValueEl = document.getElementById('dotOpacity-value');
        if (dotOpacityEl && dotOpacityValueEl) {
            dotOpacityEl.value = preset.dotOpacity;
            dotOpacityValueEl.textContent = preset.dotOpacity.toFixed(2);
            patternState.dotOpacity = preset.dotOpacity;
            updateDotPattern();
            updatePatternUsage();
        }
    }

    // Emboss mode
    if (preset.embossMode) {
        const embossModeSelect = document.getElementById('emboss-mode');
        if (embossModeSelect) {
            embossModeSelect.value = preset.embossMode;
            state.emboss.mode = preset.embossMode;
            updateEmbossVisibility();
            applyEmbossSettings();
        }
    }

    // Emboss intensity
    if (typeof preset.embossIntensity === 'number') {
        const embossIntensityInput = document.getElementById('emboss-intensity');
        const embossIntensityValue = document.getElementById('emboss-intensity-value');
        if (embossIntensityInput && embossIntensityValue) {
            embossIntensityInput.value = preset.embossIntensity;
            embossIntensityValue.textContent = preset.embossIntensity.toFixed(2);
            state.emboss.intensity = preset.embossIntensity;
            applyEmbossSettings();
        }
    }

    // Label position - default to 'inside' if not specified
    const labelPosOutlineBtn = document.getElementById('labelPosOutline');
    const labelPosInsideBtn = document.getElementById('labelPosInside');
    if (labelPosOutlineBtn && labelPosInsideBtn) {
        if (preset.labelPosition === 'outline') {
            labelPosOutlineBtn.click();
        } else {
            // Default to 'inside' for all presets unless explicitly set to 'outline'
            labelPosInsideBtn.click();
        }
    }

    // Motion preset
    if (preset.motionPreset) {
        const motionPresetOrbitBtn = document.getElementById('motionPresetOrbit');
        const motionPresetOffsetPathBtn = document.getElementById('motionPresetOffsetPath');
        const motionPresetNestedOrbitBtn = document.getElementById('motionPresetNestedOrbit');
        const motionPresetNestedOrbitGrowBtn = document.getElementById('motionPresetNestedOrbitGrow');
        
        if (motionPresetOrbitBtn && motionPresetOffsetPathBtn && motionPresetNestedOrbitBtn && motionPresetNestedOrbitGrowBtn) {
            if (preset.motionPreset === 'orbit') {
                motionPresetOrbitBtn.click();
            } else if (preset.motionPreset === 'offset-path') {
                motionPresetOffsetPathBtn.click();
            } else if (preset.motionPreset === 'nested-orbit') {
                motionPresetNestedOrbitBtn.click();
            } else if (preset.motionPreset === 'nested-orbit-grow') {
                motionPresetNestedOrbitGrowBtn.click();
            }
        }
    }

    // Apply background changes
    applyBackground();
}

/**
 * Reset all controls and state to default values (initial page load state)
 */
function resetToDefault() {
    // Deep copy DEFAULT_STATE back into state
    const defaultStateCopy = JSON.parse(JSON.stringify(DEFAULT_STATE));
    const defaultPatternCopy = JSON.parse(JSON.stringify(DEFAULT_PATTERN_STATE));
    
    // Copy all properties from default state
    Object.keys(defaultStateCopy).forEach(key => {
        if (key === 'rings') {
            // Deep copy rings array
            state.rings = defaultStateCopy.rings.map(ring => ({ ...ring }));
        } else if (typeof defaultStateCopy[key] === 'object' && defaultStateCopy[key] !== null && !Array.isArray(defaultStateCopy[key])) {
            // Deep copy nested objects
            Object.assign(state[key], defaultStateCopy[key]);
        } else {
            // Copy primitive values
            state[key] = defaultStateCopy[key];
        }
    });
    
    // Copy pattern state
    Object.assign(patternState, defaultPatternCopy);
    
    // Background type
    const bgTypeSelect = document.getElementById('bg-type');
    if (bgTypeSelect) {
        bgTypeSelect.value = state.bg.type;
        updateBackgroundVisibility();
    }
    
    // Background solid color
    const bgSolidPicker = document.getElementById('bg-color');
    const bgSolidHex = document.getElementById('bg-color-hex');
    if (bgSolidPicker && bgSolidHex) {
        bgSolidPicker.value = state.bg.color;
        bgSolidHex.value = state.bg.color;
    }
    
    // Background gradient color A
    const bgGradAPicker = document.getElementById('bg-color-a');
    const bgGradAHex = document.getElementById('bg-color-a-hex');
    if (bgGradAPicker && bgGradAHex) {
        bgGradAPicker.value = state.bg.colorA;
        bgGradAHex.value = state.bg.colorA;
    }
    
    // Background gradient color B
    const bgGradBPicker = document.getElementById('bg-color-b');
    const bgGradBHex = document.getElementById('bg-color-b-hex');
    if (bgGradBPicker && bgGradBHex) {
        bgGradBPicker.value = state.bg.colorB;
        bgGradBHex.value = state.bg.colorB;
    }
    
    // Gradient angle
    const bgAngleInput = document.getElementById('bg-angle');
    const bgAngleValue = document.getElementById('bg-angle-value');
    if (bgAngleInput && bgAngleValue) {
        bgAngleInput.value = state.bg.angle;
        bgAngleValue.textContent = `${state.bg.angle}°`;
    }
    
    // Font size
    const fontSizeInput = document.getElementById('font-size');
    const fontSizeValue = document.getElementById('font-size-value');
    if (fontSizeInput && fontSizeValue) {
        fontSizeInput.value = state.labels.fontSize;
        fontSizeValue.textContent = `${state.labels.fontSize}px`;
        updateLabelStyles();
    }
    
    // Font weight
    const fontWeightSelect = document.getElementById('font-weight');
    if (fontWeightSelect) {
        fontWeightSelect.value = String(state.labels.fontWeight);
        updateLabelStyles();
    }
    
    // Text color
    const textColorPicker = document.getElementById('textColorPicker');
    const textColorHex = document.getElementById('textColorHex');
    if (textColorPicker && textColorHex) {
        textColorPicker.value = state.textColor;
        textColorHex.value = state.textColor;
        updateTextColors();
    }
    
    // Total labels
    const totalLabelsInput = document.getElementById('total-labels');
    const totalLabelsValue = document.getElementById('total-labels-value');
    if (totalLabelsInput && totalLabelsValue) {
        totalLabelsInput.value = state.labels.total;
        totalLabelsValue.textContent = state.labels.total;
        applyTotalLabels(state.labels.total);
    }
    
    // Numbers only
    const numbersOnlyToggle = document.getElementById('numbers-only-toggle');
    if (numbersOnlyToggle) {
        numbersOnlyToggle.checked = patternState.style === 'numbers-only';
        const patternStyleEl = document.getElementById('patternStyle');
        if (patternStyleEl) {
            patternStyleEl.value = 'flat';
        }
        updateDotPattern();
        updatePatternUsage();
        updatePatternAppearance();
    }
    
    // Circle stroke width
    const circleStrokeWidthInput = document.getElementById('circleStrokeWidth');
    const circleStrokeWidthValue = document.getElementById('circleStrokeWidth-value');
    if (circleStrokeWidthInput && circleStrokeWidthValue) {
        circleStrokeWidthInput.value = String(state.circleStrokeWidth);
        circleStrokeWidthValue.textContent = String(state.circleStrokeWidth);
        updateCircleStrokeWidth();
    }
    
    // Circle color
    const circleColorPicker = document.getElementById('circleColorPicker');
    const circleColorHex = document.getElementById('circleColorHex');
    if (circleColorPicker && circleColorHex) {
        circleColorPicker.value = state.circleColor;
        circleColorHex.value = state.circleColor;
        updateCircleColors();
    }
    
    // Number of rings
    const ringCountInput = document.getElementById('ring-count');
    const ringCountValue = document.getElementById('ring-count-value');
    if (ringCountInput && ringCountValue) {
        ringCountInput.value = state.rings.length;
        ringCountValue.textContent = state.rings.length;
        regenerateRings();
        regenerateLabels();
    }
    
    // Pattern fill enabled
    const patternFillEnabledEl = document.getElementById('patternFillEnabled');
    if (patternFillEnabledEl) {
        patternFillEnabledEl.value = patternState.enabled ? 'on' : 'off';
        updatePatternUsage();
    }
    
    // Pattern style
    const patternStyleEl = document.getElementById('patternStyle');
    if (patternStyleEl) {
        patternStyleEl.value = patternState.style;
        updateDotPattern();
        updatePatternUsage();
        updatePatternAppearance();
    }
    
    // Dot color
    const dotColorInput = document.getElementById('dotColor');
    if (dotColorInput) {
        dotColorInput.value = patternState.dotColor;
        updateDotPattern();
    }
    
    // Dot size
    const dotSizeEl = document.getElementById('dotSize');
    const dotSizeValueEl = document.getElementById('dotSize-value');
    if (dotSizeEl && dotSizeValueEl) {
        dotSizeEl.value = patternState.dotSize;
        dotSizeValueEl.textContent = patternState.dotSize.toFixed(1);
        updateDotPattern();
        updatePatternUsage();
    }
    
    // Dot spacing
    const dotSpacingEl = document.getElementById('dotSpacing');
    const dotSpacingValueEl = document.getElementById('dotSpacing-value');
    if (dotSpacingEl && dotSpacingValueEl) {
        dotSpacingEl.value = patternState.dotSpacing;
        dotSpacingValueEl.textContent = Math.round(patternState.dotSpacing);
        updateDotPattern();
        updatePatternUsage();
    }
    
    // Dot opacity
    const dotOpacityEl = document.getElementById('dotOpacity');
    const dotOpacityValueEl = document.getElementById('dotOpacity-value');
    if (dotOpacityEl && dotOpacityValueEl) {
        dotOpacityEl.value = patternState.dotOpacity;
        dotOpacityValueEl.textContent = patternState.dotOpacity.toFixed(2);
        updateDotPattern();
        updatePatternUsage();
    }
    
    // Emboss mode
    const embossModeSelect = document.getElementById('emboss-mode');
    if (embossModeSelect) {
        embossModeSelect.value = state.emboss.mode;
        updateEmbossVisibility();
        applyEmbossSettings();
    }
    
    // Emboss intensity
    const embossIntensityInput = document.getElementById('emboss-intensity');
    const embossIntensityValue = document.getElementById('emboss-intensity-value');
    if (embossIntensityInput && embossIntensityValue) {
        embossIntensityInput.value = state.emboss.intensity;
        embossIntensityValue.textContent = state.emboss.intensity.toFixed(2);
        applyEmbossSettings();
    }
    
    // Apply background changes
    applyBackground();
    
    // Note: Motion behaviour buttons are NOT changed (as requested)
}

/**
 * Update pattern usage on circles (fill and mask)
 */
function updatePatternUsage() {
    if (!rings) return;
    
    rings.forEach(ring => {
        if (!ring.circleElement) return;
        
        if (!patternState.enabled || patternState.style === 'numbers-only') {
            ring.circleElement.setAttribute('fill', 'none');
            ring.circleElement.removeAttribute('mask');
        } else {
            // Pattern is enabled and style is flat
            ring.circleElement.setAttribute('fill', 'url(#dotPattern)');
            ring.circleElement.removeAttribute('mask');
        }
    });
    
    // Also update circle appearance (stroke visibility)
    updatePatternAppearance();
}

/**
 * Update circle appearance based on pattern style
 */
function updatePatternAppearance() {
    if (!rings) return;
    
    rings.forEach(ring => {
        if (!ring.circleElement) return;
        
        if (patternState.style === 'numbers-only') {
            // Hide circle outline but keep number (numbers are in separate text elements)
            ring.circleElement.setAttribute('stroke-opacity', '0');
            ring.circleElement.setAttribute('fill', 'none');
        } else {
            // Restore outline
            ring.circleElement.setAttribute('stroke', state.circleColor);
            ring.circleElement.setAttribute('stroke-width', state.circleStrokeWidth);
            ring.circleElement.setAttribute('stroke-opacity', '1');
        }
    });
}

/**
 * Legacy function name for compatibility
 */
function updateCircleFills() {
    updatePatternUsage();
}

/**
 * Compute ring center with image constraint and brightness factor
 */
function getRingCenterData(ring, maxRadius, svgWidth, svgHeight) {
    if (typeof ring.baseOffsetX === 'undefined') ring.baseOffsetX = ring.offsetX || 0;
    if (typeof ring.baseOffsetY === 'undefined') ring.baseOffsetY = ring.offsetY || 0;
    
    const ox = ring.baseOffsetX;
    const oy = ring.baseOffsetY;
    
    // Base center in SVG coordinates
    const cx = svgWidth / 2;
    const cy = svgHeight / 2;
    const centerX = cx + ox * maxRadius;
    const centerY = cy + oy * maxRadius;
    
    return { centerX, centerY };
}

/**
 * Update ring position and radius
 */
function updateRingPositionAndRadius(ring) {
    const svgWidth = svgSize;
    const svgHeight = svgSize;
    
    const { centerX, centerY } = getRingCenterData(
        ring,
        maxRadius,
        svgWidth,
        svgHeight
    );
    
    const radius = ring.radiusFactor * maxRadius;
    ring.radiusPx = radius;
    
    // Update circle element
    if (ring.circleElement) {
        ring.circleElement.setAttribute('cx', centerX);
        ring.circleElement.setAttribute('cy', centerY);
        ring.circleElement.setAttribute('r', radius);
    }
    
    return { centerX, centerY, radius };
}

/**
 * Get ring center offsets, blending base offsets with image targets if enabled
 * (Legacy function - kept for compatibility, but prefer getRingCenterData)
 */
function getRingCenterOffsets(ring) {
    // Ensure base offsets exist
    if (typeof ring.baseOffsetX === 'undefined') ring.baseOffsetX = ring.offsetX || 0;
    if (typeof ring.baseOffsetY === 'undefined') ring.baseOffsetY = ring.offsetY || 0;
    
    let ox = ring.baseOffsetX;
    let oy = ring.baseOffsetY;
    
    if (imageField.enabled && imageField.spots && imageField.spots.length > 0 &&
        typeof ring.imageTargetOffsetX === 'number' &&
        typeof ring.imageTargetOffsetY === 'number') {
        
        const t = imageField.influence;
        // simple lerp toward image target
        ox = ox * (1 - t) + ring.imageTargetOffsetX * t;
        oy = oy * (1 - t) + ring.imageTargetOffsetY * t;
    }
    
    return { ox, oy };
}

// ============================================================================
// COLOR HELPERS
// ============================================================================
/**
 * Normalize hex color input
 */
function normalizeHex(input) {
    if (!input) return null;
    let v = input.trim().toUpperCase();
    
    if (!v.startsWith('#')) v = '#' + v;
    if (v.length === 4 || v.length === 7) {
        const hex = v.slice(1);
        if (/^[0-9A-F]+$/.test(hex)) {
            return v;
        }
    }
    return null;
}

/**
 * Update circle stroke colors
 */
function updateCircleColors() {
    const svg = document.getElementById('scene');
    svg.querySelectorAll('circle').forEach(c => {
        c.setAttribute('stroke', state.circleColor);
    });
    // Update pattern appearance (stroke visibility)
    updatePatternAppearance();
}

/**
 * Update text fill colors
 */
function updateTextColors() {
    const svg = document.getElementById('scene');
    svg.querySelectorAll('text').forEach(t => {
        t.setAttribute('fill', state.textColor);
    });
}

/**
 * Update circle stroke width
 */
function updateCircleStrokeWidth() {
    const svg = document.getElementById('scene');
    rings.forEach(ring => {
        ring.baseStrokeWidth = state.circleStrokeWidth;
        if (ring.circleElement) {
            // Only update if not currently in alignment stroke boost
            if (!ring.resetStrokeStart) {
                ring.circleElement.setAttribute('stroke-width', state.circleStrokeWidth);
            }
        }
    });
    // Update pattern appearance (stroke visibility)
    updatePatternAppearance();
}

/**
 * Compute inner radius for labels on a given ring
 * Uses labelPosition mode to choose radius
 */
function getLabelRadiusForRing(ring) {
    const baseRadius = ring.radiusPx || (ring.radiusFactor * maxRadius);
    if (state.labelPosition === 'outline') {
        return baseRadius;
    }
    // 'inside' mode – slightly inside the stroke for all rings
    const insideFactor = 0.88;
    return baseRadius * insideFactor;
}

// ============================================================================
// BACKGROUND MANAGEMENT
// ============================================================================
/**
 * Show/hide background controls based on selected type (solid vs gradient)
 */
function updateBackgroundVisibility() {
    const solidControls = document.getElementById('bg-solid-controls');
    const gradientControls = document.getElementById('bg-gradient-controls');
    
    if (state.bg.type === 'solid') {
        solidControls.style.display = 'block';
        gradientControls.style.display = 'none';
    } else {
        solidControls.style.display = 'none';
        gradientControls.style.display = 'block';
    }
}

/**
 * Show/hide emboss intensity slider based on emboss mode
 */
function updateEmbossVisibility() {
    const intensityControl = document.getElementById('emboss-intensity-control');
    if (state.emboss.mode === 'none') {
        intensityControl.style.display = 'none';
    } else {
        intensityControl.style.display = 'block';
    }
}

/**
 * Apply background styling to visual area
 * Supports both solid color and linear gradient
 */
function applyBackground() {
    const visualArea = document.querySelector('.visual-area');
    
    if (state.bg.type === 'solid') {
        visualArea.style.background = state.bg.color;
        visualArea.style.backgroundImage = 'none';
    } else {
        const { colorA, colorB, angle } = state.bg;
        visualArea.style.background = `linear-gradient(${angle}deg, ${colorA}, ${colorB})`;
    }
}

// ============================================================================
// RING GENERATION
// ============================================================================
/**
 * Dynamically generate UI controls for each ring
 * Creates sliders for radius factor and rotation speed per ring
 */
function generateRingControls() {
    const container = document.getElementById('ring-controls');
    container.innerHTML = '';
    
    state.rings.forEach((ring, index) => {
        const ringControl = document.createElement('div');
        ringControl.className = 'ring-control';
        ringControl.innerHTML = `
            <h3>Ring ${index + 1}</h3>
            <div class="control-item">
                <label>Radius Factor:</label>
                <input type="range" class="ring-radius" data-index="${index}" 
                       min="0.1" max="1" step="0.01" value="${ring.radiusFactor}">
                <span class="ring-radius-value">${(ring.radiusFactor * 100).toFixed(0)}%</span>
            </div>
            <div class="control-item">
                <label>Rotation Speed:</label>
                <input type="range" class="ring-speed" data-index="${index}" 
                       min="-0.02" max="0.02" step="0.001" value="${ring.speed}">
                <span class="ring-speed-value">${ring.speed.toFixed(3)}</span>
            </div>
            <div class="control-item ring-offsets">
                <label>Offset X:</label>
                <input type="range" class="ringOffsetX" data-index="${index}" 
                       min="-0.5" max="0.5" step="0.01" value="${ring.offsetX || 0}">
                <span class="ring-offset-x-value">${(ring.offsetX || 0).toFixed(2)}</span>
            </div>
            <div class="control-item ring-offsets">
                <label>Offset Y:</label>
                <input type="range" class="ringOffsetY" data-index="${index}" 
                       min="-0.5" max="0.5" step="0.01" value="${ring.offsetY || 0}">
                <span class="ring-offset-y-value">${(ring.offsetY || 0).toFixed(2)}</span>
            </div>
        `;
        container.appendChild(ringControl);
        
        // Add event listeners
        const radiusInput = ringControl.querySelector('.ring-radius');
        const speedInput = ringControl.querySelector('.ring-speed');
        const offsetXInput = ringControl.querySelector('.ringOffsetX');
        const offsetYInput = ringControl.querySelector('.ringOffsetY');
        
        radiusInput.addEventListener('input', (e) => {
            const idx = parseInt(e.target.dataset.index);
            const value = Math.max(0.1, Math.min(1, parseFloat(e.target.value) || 0.5));
            if (state.rings[idx]) {
                state.rings[idx].radiusFactor = value;
                ringControl.querySelector('.ring-radius-value').textContent = 
                    `${(value * 100).toFixed(0)}%`;
                regenerateRings();
                regenerateLabels();
            }
        });
        
        speedInput.addEventListener('input', (e) => {
            const idx = parseInt(e.target.dataset.index);
            const value = parseFloat(e.target.value) || 0;
            // Clamp to safe range to avoid visual flicker
            const clampedValue = Math.max(-0.05, Math.min(0.05, value));
            if (state.rings[idx] && rings[idx]) {
                state.rings[idx].speed = clampedValue;
                state.rings[idx].baseSpeed = clampedValue;  // update base speed too
                rings[idx].speed = clampedValue;
                rings[idx].baseSpeed = clampedValue;
                ringControl.querySelector('.ring-speed-value').textContent = 
                    clampedValue.toFixed(3);
            }
        });

        // Offset X
        offsetXInput.addEventListener('input', (e) => {
            const idx = parseInt(e.target.dataset.index);
            const value = parseFloat(e.target.value) || 0;
            if (state.rings[idx] && rings[idx]) {
                state.rings[idx].offsetX = value;
                rings[idx].offsetX = value;
                rings[idx].baseOffsetX = value;  // Update base offset for Motion 2
                const valueDisplay = ringControl.querySelector('.ring-offset-x-value');
                if (valueDisplay) valueDisplay.textContent = value.toFixed(2);
                // Update circle center and label positions (blend with image targets if enabled)
                updateRingPositionAndRadius(rings[idx]);
                updateLabelPositions();
            }
        });

        // Offset Y
        offsetYInput.addEventListener('input', (e) => {
            const idx = parseInt(e.target.dataset.index);
            const value = parseFloat(e.target.value) || 0;
            if (state.rings[idx] && rings[idx]) {
                state.rings[idx].offsetY = value;
                rings[idx].offsetY = value;
                rings[idx].baseOffsetY = value;  // Update base offset for Motion 2
                const valueDisplay = ringControl.querySelector('.ring-offset-y-value');
                if (valueDisplay) valueDisplay.textContent = value.toFixed(2);
                // Update circle center and label positions (blend with image targets if enabled)
                updateRingPositionAndRadius(rings[idx]);
                updateLabelPositions();
            }
        });
    });
}

// ============================================================================
// RESIZE HANDLING
// ============================================================================
/**
 * Recalculate SVG dimensions and regenerate all elements on window resize
 * Maintains square aspect ratio and recalculates all positions
 */
function handleResize() {
    const visualArea = document.querySelector('.visual-area');
    const rect = visualArea.getBoundingClientRect();
    
    svgSize = Math.min(rect.width, rect.height);
    svg.setAttribute('width', svgSize);
    svg.setAttribute('height', svgSize);
    svg.setAttribute('viewBox', `0 0 ${svgSize} ${svgSize}`);
    
    cx = svgSize / 2;
    cy = svgSize / 2;
    maxRadius = svgSize * 0.4; // 40% of SVG size
    
    regenerateRings();
    regenerateLabels();
}

/**
 * Create or recreate all ring circles in the SVG
 * Clears existing rings and creates new ones based on state.rings configuration
 */
function regenerateRings() {
    // Clear existing rings
    rings.forEach(ring => {
        if (ring.circleElement && ring.circleElement.parentNode) {
            ring.circleElement.parentNode.removeChild(ring.circleElement);
        }
    });
    
    rings = [];
    
    // Create new rings
    state.rings.forEach((ringConfig, index) => {
        const radiusPx = ringConfig.radiusFactor * maxRadius;
        const offsetX = ringConfig.offsetX || 0;
        const offsetY = ringConfig.offsetY || 0;
        
        // Store base offsets (from user settings)
        const baseOffsetX = offsetX;
        const baseOffsetY = offsetY;
        
        // Create circle element first
        const circle = document.createElementNS('http://www.w3.org/2000/svg', 'circle');
        circle.setAttribute('fill', 'none');
        circle.setAttribute('stroke', state.circleColor);
        circle.setAttribute('stroke-width', state.circleStrokeWidth);
        
        const initialRotation = 0;
        rings.push({
            radiusFactor: ringConfig.radiusFactor,
            radiusPx: radiusPx,
            radius: radiusPx,
            baseRadius: radiusPx,
            rotation: initialRotation,
            baseRotation: initialRotation,  // base rotation (locked in Motion 2)
            speed: ringConfig.speed,
            baseSpeed: ringConfig.speed,  // base speed for exports and drift modulation
            speedDriftOffset: Math.random() * 10000,  // ensures rings drift differently
            baseStrokeWidth: state.circleStrokeWidth,  // base stroke width
            offsetX,
            offsetY,
            baseOffsetX,  // base offset for Motion 2
            baseOffsetY,  // base offset for Motion 2
            circleElement: circle,
            labels: []
        });
        
        svg.appendChild(circle);
        
        // Update position and radius
        updateRingPositionAndRadius(rings[rings.length - 1]);
    });
    
    updateCircleColors();
    updateCircleStrokeWidth();
    applyEmbossSettings();
    updatePatternUsage(); // Apply pattern fill if enabled
    updatePatternAppearance(); // Update stroke visibility based on style
    
    // Capture initial offsets for Offset path motion (after rings are created)
    if (initialOffsetState === null && rings.length >= 2) {
        initialOffsetState = [
            { x: state.rings[0].offsetX, y: state.rings[0].offsetY },
            { x: state.rings[1].offsetX, y: state.rings[1].offsetY }
        ];
    }
}

// ============================================================================
// LABEL GENERATION AND DISTRIBUTION
// ============================================================================
/**
 * Create or recreate all label text elements
 * Distributes labels evenly across rings, with remainder going to inner rings first
 * Each label is positioned at evenly spaced angles around its ring
 */
function regenerateLabels() {
    // Clear existing labels
    labels.forEach(label => {
        if (label.textElement && label.textElement.parentNode) {
            label.textElement.parentNode.removeChild(label.textElement);
        }
    });
    
    labels = [];
    
    if (state.labels.total <= 0 || rings.length === 0) return;
    
    // Distribute labels across rings
    const labelsPerRing = Math.floor(state.labels.total / rings.length);
    const remainder = state.labels.total % rings.length;
    
    let labelIndex = 0;
    
    rings.forEach((ring, ringIdx) => {
        const labelsOnThisRing = labelsPerRing + (ringIdx < remainder ? 1 : 0);
        
        for (let i = 0; i < labelsOnThisRing; i++) {
            const baseAngle = (2 * Math.PI * i) / labelsOnThisRing;
            const text = document.createElementNS('http://www.w3.org/2000/svg', 'text');
            text.setAttribute('text-anchor', 'middle');
            text.setAttribute('dominant-baseline', 'middle');
            text.setAttribute('font-size', state.labels.fontSize);
            text.setAttribute('font-weight', state.labels.fontWeight);
            text.setAttribute('font-family', 'system-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif');
            text.setAttribute('fill', state.textColor);
            // Add transition style for revision wave effect (opacity only, no transform)
            text.style.transition = 'opacity 0.15s ease-out';
            text.style.opacity = '0.9';
            
            labels.push({
                baseAngle: baseAngle,
                ringIndex: ringIdx,
                currentAngle: baseAngle,
                value: labelIndex + 1,
                textElement: text
            });
            
            svg.appendChild(text);
            labelIndex++;
        }
    });
}

/**
 * Update font size and weight for all existing labels
 * Called when font controls change
 */
function updateLabelStyles() {
    labels.forEach(label => {
        label.textElement.setAttribute('font-size', state.labels.fontSize);
        label.textElement.setAttribute('font-weight', state.labels.fontWeight);
        label.textElement.setAttribute('font-family', 'system-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif');
    });
}


// ============================================================================
// EMBOSS FILTER APPLICATION
// ============================================================================
/**
 * Apply emboss filter settings to all rings
 * Uses intensity to adjust filter opacity dynamically
 */
function applyEmbossSettings() {
    rings.forEach(ring => {
        if (state.emboss.mode === 'none') {
            ring.circleElement.removeAttribute('filter');
        } else {
            const filterId = state.emboss.mode === 'strong' ? 'emboss-strong' : 'emboss-subtle';
            ring.circleElement.setAttribute('filter', `url(#${filterId})`);
            
            // Adjust opacity based on intensity
            // Get the filter element and update its opacity
            const filter = document.getElementById(filterId);
            if (filter) {
                const shadows = filter.querySelectorAll('feDropShadow');
                shadows.forEach((shadow, idx) => {
                    const baseOpacity = idx === 0 
                        ? (state.emboss.mode === 'strong' ? 0.35 : 0.25)
                        : (state.emboss.mode === 'strong' ? 0.8 : 0.6);
                    const adjustedOpacity = baseOpacity * (0.5 + state.emboss.intensity * 0.5);
                    shadow.setAttribute('flood-opacity', adjustedOpacity);
                });
            }
        }
    });
}


// ============================================================================
// ANIMATION LOGIC
// ============================================================================
/**
 * Update positions of all labels based on current ring rotations
 * Converts polar coordinates (angle, radius) to cartesian (x, y)
 * Normalizes angles to [0, 2π) range
 */
function updateLabelPositions() {
    labels.forEach(label => {
        const ring = rings[label.ringIndex];
        if (!ring) return;
        
        label.currentAngle = label.baseAngle + ring.rotation;
        
        // Normalize angle to [0, 2π)
        while (label.currentAngle < 0) label.currentAngle += 2 * Math.PI;
        while (label.currentAngle >= 2 * Math.PI) label.currentAngle -= 2 * Math.PI;
        
        const labelRadius = getLabelRadiusForRing(ring);
        // Use getRingCenterData to get the actual center (with image constraints)
        const { centerX, centerY } = getRingCenterData(ring, maxRadius, svgSize, svgSize);
        // Re-clamp using label radius for safety
        const minX = labelRadius;
        const maxX = svgSize - labelRadius;
        const minY = labelRadius;
        const maxY = svgSize - labelRadius;
        const cxRing = Math.max(minX, Math.min(maxX, centerX));
        const cyRing = Math.max(minY, Math.min(maxY, centerY));
        const x = cxRing + Math.cos(label.currentAngle) * labelRadius;
        const y = cyRing + Math.sin(label.currentAngle) * labelRadius;
        
        // Store base position on label object for animation
        label.baseX = x;
        label.baseY = y;
        
        // Set x,y attributes
        label.textElement.setAttribute('x', x);
        label.textElement.setAttribute('y', y);
    });
}

/**
 * Reassign numbers to labels based on their current angular position
 * Sorts all labels by angle (clockwise) and assigns sequential numbers 1..N
 * This creates the dynamic numbering effect as circles rotate
 */
function updateNumbersByAngle() {
    // Create a flat list with angle and ring index
    const sortedLabels = labels.map(label => ({
        label: label,
        angle: label.currentAngle,
        ringIndex: label.ringIndex
    }));
    
    // Sort by angle (ascending, clockwise from top)
    sortedLabels.sort((a, b) => a.angle - b.angle);
    
    // Assign new values sequentially
    sortedLabels.forEach((item, index) => {
        item.label.value = index + 1;
        item.label.textElement.textContent = index + 1;
    });
}


/**
 * Main animation loop
 * Updates ring rotations, label positions, and number assignments each frame
 * Only updates rotations when animation is playing
 */
/**
 * Main animation loop
 * Updates ring rotations, label positions, and number assignments each frame
 * Only updates rotations when animation is playing
 */
function animate(timestamp) {
    // Calculate normalized loop time for preview only (keeps old UI behaviour)
    const loopDurationSelect = document.getElementById('loopDuration');
    const durationSeconds = Number(loopDurationSelect?.value) || 5;
    const elapsed = (timestamp - startTime) / 1000;
    const loopT = (elapsed % durationSeconds) / durationSeconds; // 0-1

    // No more lighting drift or revision wave here.

    if (!alignmentState.lastAlignTime) {
        alignmentState.lastAlignTime = timestamp;
    }

    if (state.animation.playing && state.motionPreset === 'orbit') {
        const timeSinceLastAlign = timestamp - alignmentState.lastAlignTime;

        // Start pre-alignment if enough time has passed and we're not already aligning/pre-aligning
        if (!alignmentState.active && !alignmentState.doPreAlign && timeSinceLastAlign >= ALIGN_INTERVAL_MS) {
            alignmentState.preAlignStart = timestamp;
            alignmentState.doPreAlign = true;
            alignmentState.lastAlignTime = timestamp;
        }

        // Handle pre-alignment slowdown and stroke width boost
        if (alignmentState.doPreAlign) {
            const preElapsed = timestamp - alignmentState.preAlignStart;
            const t = Math.min(preElapsed / PRE_ALIGN_DURATION_MS, 1);
            const ease = easeOutCubic(t);

            // Slow down all rings smoothly
            rings.forEach(ring => {
                const slowed = ring.baseSpeed * (1 - 0.7 * ease);
                ring.rotation += slowed;
            });

            // Stroke width boost
            rings.forEach(ring => {
                const boostedWidth = ring.baseStrokeWidth + ALIGN_STROKE_BOOST * ease;
                ring.circleElement.setAttribute('stroke-width', boostedWidth);
            });

            if (preElapsed >= PRE_ALIGN_DURATION_MS) {
                alignmentState.doPreAlign = false;
                startAlignment(timestamp);
            }

            // Update positions during pre-align
            updateLabelPositions();
            updateNumbersByAngle();

            lastTimestamp = timestamp;
            if (!isExportingSequence) {
                animationId = requestAnimationFrame(animate);
            }
            return; // stop here so normal flow doesn't run this frame
        }

        if (alignmentState.active) {
            const elapsed = timestamp - alignmentState.startTime;
            const tRaw = Math.min(Math.max(elapsed / ALIGN_DURATION_MS, 0), 1);
            const t = easeInOutCubic(tRaw);

            // Interpolate rotations toward target
            rings.forEach((ring, i) => {
                const start = alignmentState.startRotations[i] || 0;
                const target = alignmentState.targetRotations[i] || 0;
                ring.rotation = start + (target - start) * t;
            });

            // When done, stop alignment and keep rings at the aligned rotation
            if (elapsed >= ALIGN_DURATION_MS) {
                alignmentState.active = false;
                rings.forEach((ring, i) => {
                    ring.rotation = alignmentState.targetRotations[i] || 0;
                    // Start easing stroke width back to normal
                    ring.resetStrokeStart = timestamp;
                });
            }
        } else {
            // Normal free rotation with speed modulation when not aligning
            rings.forEach(ring => {
                // Compute speed drift modulation (slow sine wave)
                const t = timestamp * 0.0001; // super slow
                const drift = 1 + Math.sin(t + ring.speedDriftOffset) * 0.15; // ±15% modulation
                const effectiveSpeed = ring.baseSpeed * drift;
                
                ring.rotation += effectiveSpeed;
                // Keep rotation in reasonable range to avoid overflow
                // Normalize periodically to prevent precision loss
                if (Math.abs(ring.rotation) > 2 * Math.PI * 10) {
                    ring.rotation = ring.rotation % (2 * Math.PI);
                }
            });
        }

        // Ease stroke width back to normal after alignment
        rings.forEach(ring => {
            if (ring.resetStrokeStart) {
                const rsElapsed = timestamp - ring.resetStrokeStart;
                const t2 = Math.min(rsElapsed / 200, 1);
                const backEase = easeOutCubic(t2);

                const sw = ring.baseStrokeWidth + (ALIGN_STROKE_BOOST * (1 - backEase));
                ring.circleElement.setAttribute('stroke-width', sw);

                if (t2 === 1) {
                    ring.resetStrokeStart = null;
                }
            }
        });
    }
    
    // Handle Motion 2: simple constant rotation (no alignment)
    if (state.animation.playing && state.motionPreset === 'offset-path') {
        // Simple constant rotation for each ring, no alignment
        rings.forEach(ring => {
            const speed = ring.baseSpeed || 0;
            ring.rotation += speed;
            
            // Optional: keep angle bounded
            if (ring.rotation > Math.PI * 2 || ring.rotation < -Math.PI * 2) {
                ring.rotation = ring.rotation % (Math.PI * 2);
            }
        });
    }
    
    // Handle Motion 3 & 4: simple constant rotation (no alignment)
    if (state.animation.playing && (state.motionPreset === 'nested-orbit' || state.motionPreset === 'nested-orbit-grow')) {
        rings.forEach(ring => {
            const speed = ring.baseSpeed || 0;
            ring.rotation += speed;
            
            if (ring.rotation > Math.PI * 2 || ring.rotation < -Math.PI * 2) {
                ring.rotation = ring.rotation % (Math.PI * 2);
            }
        });
    }
    
    // Handle Motion 2: offset-path animation
    if (state.motionPreset === 'offset-path') {
        if (!motion2StartTime) motion2StartTime = timestamp;
        
        const elapsed = timestamp - motion2StartTime;
        const elapsedSeconds = elapsed / 1000;
        
        updateOffsetPathMotion(elapsedSeconds);
    } else if (state.motionPreset === 'nested-orbit' || state.motionPreset === 'nested-orbit-grow') {
        // MOTION 3 & 4: nested orbit (shared offset logic)
        applyNestedOrbitOffsets(timestamp);
    } else {
        // Motion 1 ("orbit"): offsets fixed at base; rotation handled by orbit logic above
        rings.forEach(ring => {
            ring.offsetX = ring.baseOffsetX;
            ring.offsetY = ring.baseOffsetY;
            
            // Update circle center position and radius (blend with image targets if enabled)
            updateRingPositionAndRadius(ring);
        });
    }
    
    // Handle Motion 4: label growth animation
    if (state.motionPreset === 'nested-orbit-grow') {
        if (!motion4StartTime) motion4StartTime = timestamp;
        
        const elapsedLabels = timestamp - motion4StartTime;
        const phase = (elapsedLabels / MOTION4_LABEL_CYCLE_MS) % 1; // 0..1
        
        // Ping-pong 0→1→0 for a smooth up/down cycle
        const ping = phase < 0.5 ? (phase / 0.5) : (1 - (phase - 0.5) / 0.5); // 0..1..0
        const eased = easeInOutCubic(Math.min(Math.max(ping, 0), 1));
        
        const minL = MOTION4_MIN_LABELS;
        const maxL = MOTION4_MAX_LABELS;
        const targetLabels = minL + (maxL - minL) * eased;
        
        applyTotalLabels(targetLabels);
    }
    
    // Always update positions (even when paused, in case UI changed)
    updateLabelPositions();
    
    // Reassign numbers based on new angular positions
    updateNumbersByAngle();
    
    lastTimestamp = timestamp;
    if (!isExportingSequence) {
        animationId = requestAnimationFrame(animate);
    }
}

/**
 * Start the animation loop
 * Uses requestAnimationFrame for smooth, browser-optimized animation
 */
function startAnimation() {
    if (!animationId) {
        animationId = requestAnimationFrame(animate);
    }
}

/**
 * Stop the animation loop
 */
function stopAnimation() {
    if (animationId) {
        cancelAnimationFrame(animationId);
        animationId = null;
    }
}

// ============================================================================
// EXPORT FUNCTIONS
// ============================================================================
/**
 * Get export dimensions from preset string
 */
function getExportSize(preset) {
    switch (preset) {
        case '2160x2700': return { width: 2160, height: 2700 };
        case '2160x2160': return { width: 2160, height: 2160 };
        default: return { width: 2160, height: 2700 };
    }
}

/**
 * Export current frame as PNG
 * Does not modify the on-screen SVG or animation state
 */
function exportCurrentFrameAsPng() {
    try {
        const { width, height } = getExportSize(state.exportPreset);
        const svgElement = document.getElementById('scene');
        
        // Serialize SVG
        const serializer = new XMLSerializer();
        const svgString = serializer.serializeToString(svgElement);
        const blob = new Blob([svgString], { type: 'image/svg+xml;charset=utf-8' });
        const url = URL.createObjectURL(blob);
        
        // Create offscreen canvas
        const canvas = document.createElement('canvas');
        canvas.width = width;
        canvas.height = height;
        const ctx = canvas.getContext('2d');
        
        // Load SVG as image and draw to canvas
        const img = new Image();
        img.onload = () => {
            // Clear canvas and draw background using unified function
            ctx.clearRect(0, 0, canvas.width, canvas.height);
            drawBackgroundToCanvas(ctx, canvas.width, canvas.height);
            
            // Draw SVG scaled to fit while preserving aspect ratio
            const svgW = img.width;
            const svgH = img.height;
            const svgAspect = svgW / svgH;
            const canvasAspect = canvas.width / canvas.height;
            
            let drawW, drawH, offsetX, offsetY;
            
            if (svgAspect > canvasAspect) {
                // SVG is "wider" than canvas → full width, adjust height
                drawW = canvas.width;
                drawH = canvas.width / svgAspect;
                offsetX = 0;
                offsetY = (canvas.height - drawH) / 2;
            } else {
                // SVG is "taller" → full height, adjust width
                drawH = canvas.height;
                drawW = canvas.height * svgAspect;
                offsetY = 0;
                offsetX = (canvas.width - drawW) / 2;
            }
            
            ctx.drawImage(img, offsetX, offsetY, drawW, drawH);
            URL.revokeObjectURL(url);
            
            // Convert to PNG blob and download
            canvas.toBlob((pngBlob) => {
                if (!pngBlob) return;
                const pngUrl = URL.createObjectURL(pngBlob);
                const a = document.createElement('a');
                a.href = pngUrl;
                a.download = 'rings_export.png';
                document.body.appendChild(a);
                a.click();
                document.body.removeChild(a);
                URL.revokeObjectURL(pngUrl);
            }, 'image/png');
        };
        
        img.onerror = () => {
            URL.revokeObjectURL(url);
            console.error('Failed to load SVG for export');
        };
        
        img.src = url;
    } catch (error) {
        console.error('Export failed:', error);
    }
}

// ============================================================================
// UNIFIED DRAWING FUNCTIONS (for export and preview)
// ============================================================================
/**
 * Draw background to canvas context using the same logic as live preview
 * This ensures gradient angles and colors match exactly
 * @param {CanvasRenderingContext2D} ctx - Canvas context
 * @param {number} width - Canvas width
 * @param {number} height - Canvas height
 */
function drawBackgroundToCanvas(ctx, width, height) {
    if (state.bg.type === 'solid') {
        ctx.fillStyle = state.bg.color;
        ctx.fillRect(0, 0, width, height);
    } else {
        // Match CSS linear-gradient angle behavior exactly
        // CSS: 0deg = to top, 90deg = to right, 180deg = to bottom, 270deg = to left
        // CSS angles are measured clockwise from the top (0deg)
        const angleDeg = state.bg.angle;
        const angleRad = (angleDeg * Math.PI) / 180;
        
        // CSS linear-gradient angle represents the direction the gradient line points
        // We need to convert this to canvas coordinates where:
        // - CSS 0deg (up) = canvas angle of -90deg (or 270deg)
        // - CSS 90deg (right) = canvas angle of 0deg
        // - CSS 180deg (down) = canvas angle of 90deg
        // Formula: canvasAngle = CSSangle - 90deg
        const canvasAngle = angleRad - Math.PI / 2;
        
        // Calculate gradient line that spans the canvas
        // Use diagonal to ensure full coverage at any angle
        const length = Math.sqrt(width * width + height * height);
        const centerX = width / 2;
        const centerY = height / 2;
        
        // Calculate start and end points along the gradient line direction
        const startX = centerX - Math.cos(canvasAngle) * length / 2;
        const startY = centerY - Math.sin(canvasAngle) * length / 2;
        const endX = centerX + Math.cos(canvasAngle) * length / 2;
        const endY = centerY + Math.sin(canvasAngle) * length / 2;
        
        const gradient = ctx.createLinearGradient(startX, startY, endX, endY);
        gradient.addColorStop(0, state.bg.colorA);
        gradient.addColorStop(1, state.bg.colorB);
        ctx.fillStyle = gradient;
        ctx.fillRect(0, 0, width, height);
    }
}

// ============================================================================
// MOTION UPDATE FOR EXPORT (reuses existing motion logic)
// ============================================================================
/**
 * Update motion state at a specific time (in seconds) for export
 * This function extracts the motion update logic from animate() and adapts it
 * to work with a timeSeconds parameter instead of timestamp
 * @param {number} timeSeconds - Time in seconds from start
 */
function updateMotionFromTime(timeSeconds) {
    // Convert seconds to milliseconds for timestamp-based functions
    // Use a base timestamp (0) and add our time to simulate elapsed time
    const baseTimestamp = 0;
    const timestamp = baseTimestamp + timeSeconds * 1000;
    
    // Handle different motion presets using the same logic as animate()
    if (state.motionPreset === 'orbit') {
        // Orbit export: approximate live behavior (including snap-back alignment)
        // while still being a pure function of time.
        const cycleMs = ALIGN_INTERVAL_MS;
        const cycleSec = cycleMs / 1000;
        const preSec = PRE_ALIGN_DURATION_MS / 1000;
        const alignSec = ALIGN_DURATION_MS / 1000;
        const snapAmplitude = ALIGN_EXTRA_TURNS * 2 * Math.PI * 0.4; // tuned

        // Phase in the alignment cycle [0, cycleSec)
        const phase = ((timeSeconds % cycleSec) + cycleSec) % cycleSec;

        rings.forEach(ring => {
            const speed = ring.baseSpeed || 0;
            const speedRadPerSec = speed * 60; // convert from rad/frame (~60fps) to rad/sec

            // Base continuous rotation (matches preview drift on average)
            let angle = (ring.baseRotation || 0) + speedRadPerSec * timeSeconds;

            // Snap-back overlay: periodic deviation that mimics the
            // "rotate back then continue" moment.
            let delta = 0;

            if (phase < preSec) {
                // Pre-align: subtle lead-in
                const u = phase / preSec; // 0..1
                const ease = easeOutCubic(u);
                delta += -snapAmplitude * 0.3 * ease;
            } else if (phase < preSec + alignSec) {
                // Main alignment: stronger snap, then settle
                const v = (phase - preSec) / alignSec; // 0..1
                const s = Math.sin(Math.PI * v); // 0..1..0
                delta += -snapAmplitude * s;
            }

            angle += delta;

            // Normalize to [0, 2π) for clean numeric range
            ring.rotation = ((angle % (2 * Math.PI)) + (2 * Math.PI)) % (2 * Math.PI);
        });

        // Reset offsets to base for orbit
        rings.forEach(ring => {
            ring.offsetX = ring.baseOffsetX || 0;
            ring.offsetY = ring.baseOffsetY || 0;
            updateRingPositionAndRadius(ring);
        });
    } else if (state.motionPreset === 'offset-path') {
        // Use the existing updateOffsetPathMotion function (takes seconds)
        updateOffsetPathMotion(timeSeconds);
        
        // Also update rotations (same as animate() does, but accumulated over timeSeconds)
        // In animate(), rotation += speed happens every frame (~60fps)
        // Over timeSeconds, that's timeSeconds * 60 frames, so total rotation = speed * timeSeconds * 60
        rings.forEach(ring => {
            const speed = ring.baseSpeed || 0;
            // Speed is radians per frame, so over timeSeconds at 60fps: speed * 60 * timeSeconds
            // Start from baseRotation for clean looping
            ring.rotation = (ring.baseRotation || 0) + speed * 60 * timeSeconds;
            
            // Optional: keep angle bounded
            if (ring.rotation > Math.PI * 2 || ring.rotation < -Math.PI * 2) {
                ring.rotation = ring.rotation % (Math.PI * 2);
            }
        });
    } else if (state.motionPreset === 'nested-orbit' || state.motionPreset === 'nested-orbit-grow') {
        // Use the existing applyNestedOrbitOffsets function (takes timestamp in ms)
        // Set start time to base, then elapsed will be our timeSeconds
        const savedNestedOrbitStartTime = nestedOrbitStartTime;
        nestedOrbitStartTime = baseTimestamp;
        applyNestedOrbitOffsets(timestamp);
        nestedOrbitStartTime = savedNestedOrbitStartTime; // restore after
        
        // Update rotations (same as animate() does, but accumulated over timeSeconds)
        rings.forEach(ring => {
            const speed = ring.baseSpeed || 0;
            // Speed is radians per frame, so over timeSeconds at 60fps: speed * 60 * timeSeconds
            // Start from baseRotation for clean looping
            ring.rotation = (ring.baseRotation || 0) + speed * 60 * timeSeconds;
            
            if (ring.rotation > Math.PI * 2 || ring.rotation < -Math.PI * 2) {
                ring.rotation = ring.rotation % (Math.PI * 2);
            }
        });
        
        // Handle Motion 4: label growth animation (same as animate() does)
        if (state.motionPreset === 'nested-orbit-grow') {
            const savedMotion4StartTime = motion4StartTime;
            motion4StartTime = baseTimestamp;
            const elapsedLabels = timestamp;
            const phase = (elapsedLabels / MOTION4_LABEL_CYCLE_MS) % 1; // 0..1
            
            // Ping-pong 0→1→0 for a smooth up/down cycle
            const ping = phase < 0.5 ? (phase / 0.5) : (1 - (phase - 0.5) / 0.5); // 0..1..0
            const eased = easeInOutCubic(Math.min(Math.max(ping, 0), 1));
            
            const minL = MOTION4_MIN_LABELS;
            const maxL = MOTION4_MAX_LABELS;
            const targetLabels = minL + (maxL - minL) * eased;
            
            applyTotalLabels(targetLabels);
            motion4StartTime = savedMotion4StartTime; // restore after
        }
    }
    
    // Always update positions (same as animate() does)
    updateLabelPositions();
    
    // Reassign numbers based on new angular positions
    updateNumbersByAngle();
}

/**
 * Save only motion-related state (for loop detection)
 * @returns {Object} Saved motion state
 */
function saveMotionOnlyState() {
    return {
        rings: rings.map(r => ({
            rotation: r.rotation,
            offsetX: r.offsetX,
            offsetY: r.offsetY,
            baseRotation: r.baseRotation,
            baseOffsetX: r.baseOffsetX,
            baseOffsetY: r.baseOffsetY
        })),
        labels: labels.map(l => ({
            currentAngle: l.currentAngle,
            baseAngle: l.baseAngle
        })),
        nestedOrbitStartTime: nestedOrbitStartTime,
        motion2StartTime: motion2StartTime,
        motion4StartTime: motion4StartTime
    };
}

/**
 * Restore only motion-related state
 * @param {Object} saved - Saved motion state
 */
function restoreMotionOnlyState(saved) {
    if (!saved) return;
    
    rings.forEach((ring, i) => {
        if (saved.rings[i]) {
            ring.rotation = saved.rings[i].rotation;
            ring.offsetX = saved.rings[i].offsetX;
            ring.offsetY = saved.rings[i].offsetY;
            ring.baseRotation = saved.rings[i].baseRotation;
            ring.baseOffsetX = saved.rings[i].baseOffsetX;
            ring.baseOffsetY = saved.rings[i].baseOffsetY;
        }
    });
    
    labels.forEach((label, i) => {
        if (saved.labels[i]) {
            label.currentAngle = saved.labels[i].currentAngle;
            label.baseAngle = saved.labels[i].baseAngle;
        }
    });
    
    if (saved.nestedOrbitStartTime !== undefined) nestedOrbitStartTime = saved.nestedOrbitStartTime;
    if (saved.motion2StartTime !== undefined) motion2StartTime = saved.motion2StartTime;
    if (saved.motion4StartTime !== undefined) motion4StartTime = saved.motion4StartTime;
}

/**
 * Capture a motion signature at a specific time
 * Used for loop detection - returns a numeric array representing the motion state
 * @param {number} timeSeconds - Time in seconds
 * @returns {Array<number>} Motion signature
 */
function captureMotionSignature(timeSeconds) {
    // Save original state
    const originalState = saveMotionOnlyState();
    
    // Update motion to this time
    updateMotionFromTime(timeSeconds);
    
    // Build signature from ring rotations, offsets, and label angles
    const signature = [];
    
    // Include first 3 rings' rotations and offsets
    rings.slice(0, 3).forEach(ring => {
        signature.push(ring.rotation || 0);
        signature.push(ring.offsetX || 0);
        signature.push(ring.offsetY || 0);
    });
    
    // Include first 5 label angles
    labels.slice(0, 5).forEach(label => {
        signature.push(label.currentAngle || 0);
    });
    
    // Restore original state
    restoreMotionOnlyState(originalState);
    
    return signature;
}

/**
 * Compare two motion signatures
 * Returns a score (lower = more similar)
 * @param {Array<number>} a - First signature
 * @param {Array<number>} b - Second signature
 * @returns {number} Similarity score
 */
function compareMotionSignatures(a, b) {
    if (!a || !b || a.length !== b.length) return Infinity;
    let sum = 0;
    for (let i = 0; i < a.length; i++) {
        const d = a[i] - b[i];
        sum += d * d;
    }
    return sum;
}

// Export durations (seconds) per motion behaviour
// These are recording lengths, not auto-detected perfect loops.
const EXPORT_LOOP_DURATIONS = {
    'orbit': 8,              // enough to see at least one snap-back
    'offset-path': OFFSET_PATH_CYCLE, // full path lap
    'nested-orbit': 10,
    'nested-orbit-grow': 10
};

/**
 * Loop duration for export, by motion preset.
 * Ignores any UI dropdown; export is always per-preset.
 */
function getLoopDuration() {
    const preset = state.motionPreset || 'orbit';
    const base = EXPORT_LOOP_DURATIONS[preset];
    if (typeof base === 'number' && base > 0) return base;
    return 8;
}

// ============================================================================
// SEQUENCE EXPORT FUNCTIONS
// ============================================================================
/**
 * Render a specific frame to canvas with virtual rotations
 * Temporarily overrides ring rotations, renders, then restores original state
 */
function renderFrameToCanvas(width, height, overrideRotations) {
    return new Promise((resolve, reject) => {
        const svgElement = document.getElementById('scene');
        
        // If overrideRotations is provided, temporarily apply them
        // Otherwise, use the current state (which should already be updated by updateMotionFromTime)
        if (overrideRotations) {
            rings.forEach((r, i) => {
                r._savedRotation = r.rotation;      // store original
                r.rotation = overrideRotations[i];  // override
            });
            
            // Reposition everything according to these temporary rotations
            updateLabelPositions();
            updateNumbersByAngle();
        }
        
        // ---- Convert to PNG (same method as your single-frame) ----
        const serializer = new XMLSerializer();
        const svgString = serializer.serializeToString(svgElement);
        const blob = new Blob([svgString], { type: 'image/svg+xml;charset=utf-8' });
        const url = URL.createObjectURL(blob);
        
        const img = new Image();
        img.onload = () => {
            // Reuse a single canvas/context for all frames
            if (!exportCanvas) {
                exportCanvas = document.createElement('canvas');
                exportCanvasCtx = exportCanvas.getContext('2d');
            }

            const canvas = exportCanvas;
            const ctx = exportCanvasCtx;

            canvas.width = width;
            canvas.height = height;

            // Clear canvas and draw background using unified function
            ctx.clearRect(0, 0, canvas.width, canvas.height);
            drawBackgroundToCanvas(ctx, canvas.width, canvas.height);

            // Measure aspect ratio exactly like before
            const svgW = img.width;
            const svgH = img.height;
            const svgAspect = svgW / svgH;
            const canvasAspect = canvas.width / canvas.height;

            let drawW, drawH, offsetX, offsetY;

            if (svgAspect > canvasAspect) {
                drawW = canvas.width;
                drawH = canvas.width / svgAspect;
                offsetX = 0;
                offsetY = (canvas.height - drawH) / 2;
            } else {
                drawH = canvas.height;
                drawW = canvas.height * svgAspect;
                offsetY = 0;
                offsetX = (canvas.width - drawW) / 2;
            }

            ctx.drawImage(img, offsetX, offsetY, drawW, drawH);

            URL.revokeObjectURL(url);

            canvas.toBlob((pngBlob) => {
                // restore original rotations if we overrode them
                if (overrideRotations) {
                    rings.forEach((r, i) => (r.rotation = r._savedRotation));
                    updateLabelPositions();
                    updateNumbersByAngle();
                }

                if (!pngBlob) reject('PNG creation failed');
                else resolve(pngBlob);
            }, 'image/png');
        };
        
        img.onerror = reject;
        img.src = url;
    });
}

/**
 * Export PNG sequence
 * Renders multiple frames with virtual rotations and packages as ZIP
 */
async function exportPngSequence() {
    const progress = document.getElementById('exportProgress');

    try {
        // Duration (seconds) from UI / preset
        const loopDuration = getLoopDuration();
        const preset = state.exportPreset;
        const { width, height } = getExportSize(preset);

        const fps = EXPORT_FPS;                 // 60 (current setting)
        const totalFrames = Math.round(loopDuration * fps);

        if (progress) {
            progress.style.opacity = 1;
            progress.textContent = `Exporting 0 / ${totalFrames}…`;
        }

        // Snapshot motion-related state
        const savedMotion = saveMotionOnlyState();

        // Snapshot timing + globals so we can restore exactly
        const savedGlobals = {
            startTime,
            lastTimestamp,
            motion2StartTime,
            nestedOrbitStartTime,
            motion4StartTime,
            alignmentState: JSON.parse(JSON.stringify(alignmentState)),
            playing: state.animation.playing
        };

        // Stop live RAF while we record
        stopAnimation();

        // Enter export mode
        isExportingSequence = true;
        state.animation.playing = true;

        // Reset timing anchors so export starts from a clean t = 0
        startTime = 0;
        lastTimestamp = 0;
        motion2StartTime = 0;
        nestedOrbitStartTime = 0;
        motion4StartTime = 0;

        alignmentState.lastAlignTime = 0;
        alignmentState.active = false;
        alignmentState.startTime = 0;
        alignmentState.startRotations = [];
        alignmentState.targetRotations = [];
        alignmentState.doPreAlign = false;
        alignmentState.preAlignStart = 0;

        const zip = new JSZip();

        // Drive the REAL animation loop with synthetic timestamps
        for (let frame = 0; frame < totalFrames; frame++) {
            const simTimestamp = (frame / fps) * 1000; // ms since 0

            // Use the exact same logic as the live view
            animate(simTimestamp);

            if (progress && (frame === 0 || frame === totalFrames - 1 || frame % 2 === 0)) {
                progress.textContent = `Exporting ${frame + 1} / ${totalFrames}…`;
            }

            const pngBlob = await renderFrameToCanvas(width, height, null);
            const buffer = await pngBlob.arrayBuffer();

            const frameName = `frame_${String(frame + 1).padStart(4, '0')}.png`;
            zip.file(frameName, buffer);

            // Yield to UI
            await new Promise(resolve => setTimeout(resolve, 0));
        }

        // Restore motion
        restoreMotionOnlyState(savedMotion);

        // Restore globals
        startTime = savedGlobals.startTime;
        lastTimestamp = savedGlobals.lastTimestamp;
        motion2StartTime = savedGlobals.motion2StartTime;
        nestedOrbitStartTime = savedGlobals.nestedOrbitStartTime;
        motion4StartTime = savedGlobals.motion4StartTime;
        Object.assign(alignmentState, savedGlobals.alignmentState);

        state.animation.playing = savedGlobals.playing;

        isExportingSequence = false;

        // Re-render once in the restored state
        updateLabelPositions();
        updateNumbersByAngle();

        if (savedGlobals.playing) {
            startAnimation();
        }

        if (progress) {
            progress.textContent = 'Packaging…';
        }

        // Build ZIP (no compression for speed)
        const content = await zip.generateAsync({
            type: 'blob',
            compression: 'STORE'
        });

        const a = document.createElement('a');
        const url = URL.createObjectURL(content);
        a.href = url;
        a.download = 'sequence.zip';
        document.body.appendChild(a);
        a.click();
        document.body.removeChild(a);
        URL.revokeObjectURL(url);

        if (progress) {
            progress.textContent = 'Done.';
            setTimeout(() => (progress.style.opacity = 0), 1500);
        }
    } catch (error) {
        console.error('Export sequence failed:', error);

        if (progress) {
            progress.textContent = 'Export failed.';
            progress.style.opacity = 1;
            setTimeout(() => (progress.style.opacity = 0), 3000);
        }

        isExportingSequence = false;
    }
}

// Initialize on load
document.addEventListener('DOMContentLoaded', init);

