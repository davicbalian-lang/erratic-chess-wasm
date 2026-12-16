use std::cell::RefCell;
use wasm_bindgen::prelude::*;

// ============================================================================
// ERRATIC CHESS ENGINE v4.0 (Rust + 64-bit Bitboards + WASM)
// PVS + NMP + Safe RFP + LMR + Improving + CorrHist + Pawn Hash + X-Ray SEE
// ============================================================================

const EMPTY: usize = 0;
const WP: usize = 1;
const WN: usize = 2;
const WB: usize = 3;
const WR: usize = 4;
const WQ: usize = 5;
const WK: usize = 6;
const BP: usize = 7;
const BN: usize = 8;
const BB: usize = 9;
const BR: usize = 10;
const BQ: usize = 11;
const BK: usize = 12;

const FILE_A: u64 = 0x0101_0101_0101_0101;
const FILE_H: u64 = 0x8080_8080_8080_8080;
const LIGHT_SQUARES: u64 = 0x55AA_55AA_55AA_55AA;
const DARK_SQUARES: u64 = 0xAA55_AA55_AA55_AA55;

const MATE: i32 = 30_000;
const INF: i32 = 32_000;
const MAX_PLY: usize = 64;
const MAX_HISTORY: i32 = 16_384;

const TT_SEARCH_BITS: usize = 19; // 524.288 entradas
const TT_EVAL_BITS: usize = 16;   // 65.536 entradas
const PAWN_TT_SIZE: usize = 1 << 14;
const CORR_SIZE: usize = 1 << 14;

const TT_NONE: u8 = 0;
const TT_EXACT: u8 = 1;
const TT_LOWER: u8 = 2;
const TT_UPPER: u8 = 3;

const DIR_N: usize = 0;
const DIR_S: usize = 1;
const DIR_E: usize = 2;
const DIR_W: usize = 3;
const DIR_NE: usize = 4;
const DIR_NW: usize = 5;
const DIR_SE: usize = 6;
const DIR_SW: usize = 7;

const MG_VAL: [i32; 13] = [0, 82, 337, 365, 477, 1025, 0, 82, 337, 365, 477, 1025, 0];
const EG_VAL: [i32; 13] = [0, 94, 281, 297, 512, 936, 0, 94, 281, 297, 512, 936, 0];
const PHASE_INC: [i32; 13] = [0, 0, 1, 1, 2, 4, 0, 0, 1, 1, 2, 4, 0];
const SEE_VAL: [i32; 13] = [0, 100, 320, 330, 500, 900, 20000, 100, 320, 330, 500, 900, 20000];
const MVV_VAL: [i32; 13] = [0, 100, 320, 330, 500, 900, 10000, 100, 320, 330, 500, 900, 10000];

const PASSED_MG: [i32; 8] = [0, 5, 10, 20, 36, 68, 115, 0];
const PASSED_EG: [i32; 8] = [0, 12, 24, 48, 84, 148, 235, 0];

// PeSTO Piece-Square Tables (perspectiva Brancas: 0 = a8 .. 63 = h1)
const MG_PAWN_PST: [i32; 64] = [
      0,   0,   0,   0,   0,   0,   0,   0,
     98, 134,  61,  95,  68, 126,  34, -11,
     -6,   7,  26,  31,  65,  56,  25, -20,
    -14,  13,   6,  21,  23,  12,  17, -23,
    -27,  -2,  -5,  12,  17,   6,  10, -25,
    -26,  -4,  -4, -10,   3,   3,  33, -12,
    -35,  -1, -20, -23, -15,  24,  38, -22,
      0,   0,   0,   0,   0,   0,   0,   0,
];
const EG_PAWN_PST: [i32; 64] = [
      0,   0,   0,   0,   0,   0,   0,   0,
    178, 173, 158, 134, 147, 132, 165, 187,
     94, 100,  85,  67,  56,  53,  82,  84,
     32,  24,  13,   5,  -2,   4,  17,  17,
     13,   9,  -3,  -7,  -7,  -8,   3,  -1,
      4,   7,  -6,   1,   0,  -5,  -1,  -8,
     13,   8,   8,  10,  13,   0,   2,  -7,
      0,   0,   0,   0,   0,   0,   0,   0,
];
const MG_KNIGHT_PST: [i32; 64] = [
    -167, -89, -34, -49,  61, -97, -15, -107,
     -73, -41,  72,  36,  23,  62,   7,  -17,
     -47,  60,  37,  65,  84, 129,  73,   44,
      -9,  17,  19,  53,  37,  69,  18,   22,
     -13,   4,  16,  13,  28,  19,  21,   -8,
     -23,  -9,  12,  10,  19,  17,  25,  -16,
     -29, -53, -12,  -3,  -1,  18, -14,  -19,
    -105, -21, -58, -33, -17, -28, -19,  -23,
];
const EG_KNIGHT_PST: [i32; 64] = [
    -58, -38, -13, -28, -31, -27, -63, -99,
    -25,  -8, -25,  -2,  -9, -25, -24, -52,
    -24, -20,  10,   9,  -1,  -9, -19, -41,
    -17,   3,  22,  22,  22,  11,   8, -18,
    -18,  -6,  16,  25,  16,  17,   4, -18,
    -23,  -3,  -1,  15,  10,  -3, -20, -22,
    -42, -20, -10,  -5,  -2, -20, -23, -44,
    -29, -51, -23, -15, -22, -18, -50, -64,
];
const MG_BISHOP_PST: [i32; 64] = [
    -29,   4, -82, -37, -25, -42,   7,  -8,
    -26,  16, -18, -13,  30,  59,  18, -47,
    -16,  37,  43,  40,  35,  50,  37,  -2,
     -4,   5,  19,  50,  37,  37,   7,  -2,
     -6,  13,  13,  26,  34,  12,  10,   4,
      0,  15,  15,  15,  14,  27,  18,  10,
      4,  15,  16,   0,   7,  21,  33,   1,
    -33,  -3, -14, -21, -13, -12, -39, -21,
];
const EG_BISHOP_PST: [i32; 64] = [
    -14, -21, -11,  -8,  -7,  -9, -17, -24,
     -8,  -4,   7, -12,  -3, -13,  -4, -14,
      2,  -8,   0,  -1,  -2,   6,   0,   4,
     -3,   9,  12,   9,  14,  10,   3,   2,
     -6,   3,  13,  19,   7,  10,  -3,  -9,
    -12,  -3,   8,  10,  13,   3,  -7, -15,
    -14, -18,  -7,  -1,   4,  -9, -15, -27,
    -23,  -9, -23,  -5,  -9, -16,  -5, -17,
];
const MG_ROOK_PST: [i32; 64] = [
     32,  42,  32,  51,  63,   9,  31,  43,
     27,  32,  58,  62,  80,  67,  26,  44,
     -5,  19,  26,  36,  17,  45,  61,  16,
    -24, -11,   7,  26,  24,  35,  -8, -20,
    -36, -26, -12,  -1,   9,  -7,   6, -23,
    -45, -25, -16, -17,   3,   0,  -5, -33,
    -44, -16, -20,  -9,  -1,  11,  -6, -71,
    -19, -13,   1,  17,  16,   7, -37, -26,
];
const EG_ROOK_PST: [i32; 64] = [
     13,  10,  18,  15,  12,  12,   8,   5,
     11,  13,  13,  11,  -3,   3,   8,   3,
      7,   7,   7,   5,   4,  -3,  -5,  -3,
      4,   3,  13,   1,   2,   1,  -1,   2,
      3,   5,   8,   4,  -5,  -6,  -8, -11,
     -4,   0,  -5,  -1,  -7, -12,  -8, -16,
     -6,  -6,   0,   2,  -9,  -9, -11,  -3,
     -9,   2,   3,  -1,  -5, -13,   4, -20,
];
const MG_QUEEN_PST: [i32; 64] = [
    -28,   0,  29,  12,  59,  44,  43,  45,
    -24, -39,  -5,   1, -16,  57,  28,  54,
    -13, -17,   7,   8,  29,  56,  47,  57,
    -27, -27, -16, -16,  -1,  17,  -2,   1,
     -9, -26,  -9, -10,  -2,  -4,   3,  -3,
    -14,   2, -11,  -2,  -5,   2,  14,   5,
    -35,  -8,  11,   2,   8,  15,  -3,   1,
     -1, -18,  -9,  10, -15, -25, -31, -50,
];
const EG_QUEEN_PST: [i32; 64] = [
     -9,  22,  22,  27,  27,  19,  10,  20,
    -17,  20,  32,  41,  58,  25,  30,   0,
    -20,   6,   9,  49,  47,  35,  19,   9,
      3,  22,  24,  45,  57,  40,  57,  36,
    -18,  28,  19,  47,  31,  34,  39,  23,
    -16, -27,  15,   6,   9,  17,  10,   5,
    -22, -23, -30, -16, -16, -23, -36, -32,
    -33, -28, -22, -43,  -5, -32, -20, -41,
];
const MG_KING_PST: [i32; 64] = [
    -65,  23,  16, -15, -56, -34,   2,  13,
     29,  -1, -20,  -7,  -8,  -4, -38, -29,
     -9,  24,   2, -16, -20,   6,  22, -22,
    -17, -20, -12, -27, -30, -25, -14, -36,
    -49,  -1, -27, -39, -46, -44, -33, -51,
    -14, -14, -22, -46, -44, -30, -15, -27,
      1,   7,  -8, -64, -43, -16,   9,   8,
    -15,  36,  12, -54,   8, -28,  24,  14,
];
const EG_KING_PST: [i32; 64] = [
    -74, -35, -18, -18, -11,  15,   4, -17,
    -12,  17,  14,  17,  17,  38,  23,  11,
     10,  17,  23,  15,  20,  45,  44,  13,
     -8,  22,  24,  27,  26,  33,  26,   3,
    -18,  -4,  21,  24,  27,  23,   9, -11,
    -19,  -3,  11,  21,  23,  16,   7,  -9,
    -27, -11,   4,  13,  14,   4,  -5, -17,
    -53, -34, -21, -11, -28, -14, -24, -43,
];

#[derive(Clone, Copy)]
struct StyleWeights {
    mobility: i32,      // base 100
    king_attack: i32,   // base 100
    king_shield: i32,   // base 100
    pawn_struct: i32,   // base 100
    passed_pawn: i32,   // base 100
    outpost: i32,       // base 100
    bishop_pair: i32,   // base 100
    rook_activity: i32, // base 100
    center_space: i32,  // base 100
    pawn_storm: i32,    // base 100
    contempt: i32,
    tempo: i32,
}

const STYLE_BALANCED: StyleWeights = StyleWeights {
    mobility: 120,
    king_attack: 132,
    king_shield: 122,
    pawn_struct: 118,
    passed_pawn: 118,
    outpost: 125,
    bishop_pair: 122,
    rook_activity: 122,
    center_space: 120,
    pawn_storm: 60,
    contempt: 10,
    tempo: 12,
};

const STYLE_AGGRESSIVE: StyleWeights = StyleWeights {
    mobility: 138,
    king_attack: 170,
    king_shield: 112,
    pawn_struct: 98,
    passed_pawn: 118,
    outpost: 132,
    bishop_pair: 122,
    rook_activity: 138,
    center_space: 132,
    pawn_storm: 125,
    contempt: 22,
    tempo: 16,
};

const STYLE_POSITIONAL: StyleWeights = StyleWeights {
    mobility: 118,
    king_attack: 88,
    king_shield: 148,
    pawn_struct: 168,
    passed_pawn: 132,
    outpost: 165,
    bishop_pair: 148,
    rook_activity: 124,
    center_space: 148,
    pawn_storm: 25,
    contempt: 0,
    tempo: 10,
};

const STYLE_REVIEW: StyleWeights = StyleWeights {
    mobility: 115,
    king_attack: 120,
    king_shield: 120,
    pawn_struct: 115,
    passed_pawn: 115,
    outpost: 120,
    bishop_pair: 120,
    rook_activity: 120,
    center_space: 115,
    pawn_storm: 55,
    contempt: 0,
    tempo: 10,
};

fn style_from_str(name: &str) -> (u8, StyleWeights) {
    match name {
        "aggressive" => (1, STYLE_AGGRESSIVE),
        "positional" => (2, STYLE_POSITIONAL),
        _ => (0, STYLE_BALANCED),
    }
}

#[derive(Clone, Copy, Default)]
struct TTEntry {
    key: u64,
    mv: u32,
    score: i16,
    depth: i8,
    flag: u8,
}

#[derive(Clone, Copy, Default)]
struct PawnEntry {
    key: u64,
    struct_mg: i16,
    struct_eg: i16,
    pass_mg: i16,
    pass_eg: i16,
    space_mg: i16,
    w_passed: u64,
    b_passed: u64,
}

#[derive(Clone, Copy, Default)]
struct Undo {
    castle: u8,
    ep_sq: i8,
    hash: u64,
    pawn_hash: u64,
}

struct Tables {
    rays: [[u64; 64]; 8],
    knight_atk: [u64; 64],
    king_atk: [u64; 64],
    pawn_atk: [[u64; 64]; 2],
    king_zone: [[u64; 64]; 2],
    file_mask: [u64; 8],
    adj_files: [u64; 8],
    passed_mask: [[u64; 64]; 2],
    outpost_mask: [[u64; 64]; 2],
    castle_mask: [u8; 64],
    mg_table: [[i32; 64]; 13],
    eg_table: [[i32; 64]; 13],
    king_danger: [i32; 64],
    lmr: [[i32; 64]; 64],
    z_piece: [[u64; 64]; 13],
    z_side: u64,
    z_castle: [u64; 16],
    z_ep: [u64; 65],
}

impl Tables {
    fn new() -> Self {
        let mut t = Tables {
            rays: [[0; 64]; 8],
            knight_atk: [0; 64],
            king_atk: [0; 64],
            pawn_atk: [[0; 64]; 2],
            king_zone: [[0; 64]; 2],
            file_mask: [0; 8],
            adj_files: [0; 8],
            passed_mask: [[0; 64]; 2],
            outpost_mask: [[0; 64]; 2],
            castle_mask: [15; 64],
            mg_table: [[0; 64]; 13],
            eg_table: [[0; 64]; 13],
            king_danger: [0; 64],
            lmr: [[0; 64]; 64],
            z_piece: [[0; 64]; 13],
            z_side: 0,
            z_castle: [0; 16],
            z_ep: [0; 65],
        };

        t.castle_mask[0] = 7;
        t.castle_mask[4] = 3;
        t.castle_mask[7] = 11;
        t.castle_mask[56] = 13;
        t.castle_mask[60] = 12;
        t.castle_mask[63] = 14;

        for f in 0..8 {
            t.file_mask[f] = FILE_A << f;
        }
        for f in 0..8 {
            let mut m = 0u64;
            if f > 0 { m |= t.file_mask[f - 1]; }
            if f < 7 { m |= t.file_mask[f + 1]; }
            t.adj_files[f] = m;
        }

        let dir_deltas: [(i32, i32); 8] = [
            (-1, 0), (1, 0), (0, 1), (0, -1),
            (-1, 1), (-1, -1), (1, 1), (1, -1),
        ];
        let kn_deltas: [(i32, i32); 8] = [
            (-2, -1), (-2, 1), (-1, -2), (-1, 2),
            (1, -2), (1, 2), (2, -1), (2, 1),
        ];

        for sq in 0..64 {
            let r = (sq >> 3) as i32;
            let c = (sq & 7) as i32;

            for d in 0..8 {
                let (dr, dc) = dir_deltas[d];
                let mut nr = r + dr;
                let mut nc = c + dc;
                let mut ray = 0u64;
                while (0..8).contains(&nr) && (0..8).contains(&nc) {
                    ray |= 1u64 << ((nr << 3) | nc);
                    nr += dr;
                    nc += dc;
                }
                t.rays[d][sq] = ray;
            }

            let mut kn = 0u64;
            for &(dr, dc) in &kn_deltas {
                let nr = r + dr;
                let nc = c + dc;
                if (0..8).contains(&nr) && (0..8).contains(&nc) {
                    kn |= 1u64 << ((nr << 3) | nc);
                }
            }
            t.knight_atk[sq] = kn;

            let mut kg = 0u64;
            for dr in -1..=1 {
                for dc in -1..=1 {
                    if dr == 0 && dc == 0 { continue; }
                    let nr = r + dr;
                    let nc = c + dc;
                    if (0..8).contains(&nr) && (0..8).contains(&nc) {
                        kg |= 1u64 << ((nr << 3) | nc);
                    }
                }
            }
            t.king_atk[sq] = kg;
            t.king_zone[0][sq] = kg | (1u64 << sq) | (kg >> 8);
            t.king_zone[1][sq] = kg | (1u64 << sq) | (kg << 8);

            // Ataques de peão situado em sq
            let mut wp_a = 0u64;
            if r > 0 {
                if c > 0 { wp_a |= 1u64 << (sq - 9); }
                if c < 7 { wp_a |= 1u64 << (sq - 7); }
            }
            t.pawn_atk[0][sq] = wp_a;

            let mut bp_a = 0u64;
            if r < 7 {
                if c > 0 { bp_a |= 1u64 << (sq + 7); }
                if c < 7 { bp_a |= 1u64 << (sq + 9); }
            }
            t.pawn_atk[1][sq] = bp_a;

            // Máscaras de peões passados e outposts
            let mut wp_pass = 0u64;
            let mut wp_out = 0u64;
            for rr in 0..r {
                for dc in -1..=1 {
                    let cc = c + dc;
                    if (0..8).contains(&cc) {
                        let bit = 1u64 << ((rr << 3) | cc);
                        wp_pass |= bit;
                        if dc != 0 { wp_out |= bit; }
                    }
                }
            }
            t.passed_mask[0][sq] = wp_pass;
            t.outpost_mask[0][sq] = wp_out;

            let mut bp_pass = 0u64;
            let mut bp_out = 0u64;
            for rr in (r + 1)..8 {
                for dc in -1..=1 {
                    let cc = c + dc;
                    if (0..8).contains(&cc) {
                        let bit = 1u64 << ((rr << 3) | cc);
                        bp_pass |= bit;
                        if dc != 0 { bp_out |= bit; }
                    }
                }
            }
            t.passed_mask[1][sq] = bp_pass;
            t.outpost_mask[1][sq] = bp_out;
        }

        let raw_mg: [&[i32; 64]; 6] = [
            &MG_PAWN_PST, &MG_KNIGHT_PST, &MG_BISHOP_PST,
            &MG_ROOK_PST, &MG_QUEEN_PST, &MG_KING_PST,
        ];
        let raw_eg: [&[i32; 64]; 6] = [
            &EG_PAWN_PST, &EG_KNIGHT_PST, &EG_BISHOP_PST,
            &EG_ROOK_PST, &EG_QUEEN_PST, &EG_KING_PST,
        ];
        for p in 1..=6 {
            for sq in 0..64 {
                let mirror = sq ^ 56;
                t.mg_table[p][sq] = MG_VAL[p] + raw_mg[p - 1][sq];
                t.eg_table[p][sq] = EG_VAL[p] + raw_eg[p - 1][sq];
                t.mg_table[p + 6][sq] = MG_VAL[p] + raw_mg[p - 1][mirror];
                t.eg_table[p + 6][sq] = EG_VAL[p] + raw_eg[p - 1][mirror];
            }
        }

        for u in 0..64 {
            let v = (420.0 / (1.0 + (-0.24 * (u as f64 - 13.0)).exp()) - 18.0).round() as i32;
            t.king_danger[u] = v.max(0);
        }

        for d in 3..64 {
            for m in 3..64 {
                let r = (0.45 + ((d as f64).ln() * (m as f64).ln()) / 2.35).floor() as i32;
                t.lmr[d][m] = r.max(1);
            }
        }

        let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        for p in 1..=12 {
            for sq in 0..64 {
                t.z_piece[p][sq] = next_u64();
            }
        }
        t.z_side = next_u64();
        for c in 0..16 { t.z_castle[c] = next_u64(); }
        for e in 0..65 { t.z_ep[e] = next_u64(); }

        t
    }

    #[inline(always)]
    fn ray_pos(&self, dir: usize, sq: usize, occ: u64) -> u64 {
        let mut atk = self.rays[dir][sq];
        let blockers = atk & occ;
        if blockers != 0 {
            let b_sq = blockers.trailing_zeros() as usize;
            atk ^= self.rays[dir][b_sq];
        }
        atk
    }

    #[inline(always)]
    fn ray_neg(&self, dir: usize, sq: usize, occ: u64) -> u64 {
        let mut atk = self.rays[dir][sq];
        let blockers = atk & occ;
        if blockers != 0 {
            let b_sq = 63 - blockers.leading_zeros() as usize;
            atk ^= self.rays[dir][b_sq];
        }
        atk
    }

    #[inline(always)]
    fn rook_attacks(&self, sq: usize, occ: u64) -> u64 {
        self.ray_neg(DIR_N, sq, occ)
            | self.ray_pos(DIR_S, sq, occ)
            | self.ray_pos(DIR_E, sq, occ)
            | self.ray_neg(DIR_W, sq, occ)
    }

    #[inline(always)]
    fn bishop_attacks(&self, sq: usize, occ: u64) -> u64 {
        self.ray_neg(DIR_NE, sq, occ)
            | self.ray_neg(DIR_NW, sq, occ)
            | self.ray_pos(DIR_SE, sq, occ)
            | self.ray_pos(DIR_SW, sq, occ)
    }
}

#[inline(always)]
fn pack_move(from: usize, to: usize, cap: usize, promo: usize, ep: usize, cst: usize, dp: usize) -> u32 {
    (from as u32)
        | ((to as u32) << 6)
        | ((cap as u32) << 12)
        | ((promo as u32) << 16)
        | ((ep as u32) << 20)
        | ((cst as u32) << 21)
        | ((dp as u32) << 22)
}

#[inline(always)]
fn m_from(m: u32) -> usize { (m & 63) as usize }
#[inline(always)]
fn m_to(m: u32) -> usize { ((m >> 6) & 63) as usize }
#[inline(always)]
fn m_cap(m: u32) -> usize { ((m >> 12) & 15) as usize }
#[inline(always)]
fn m_promo(m: u32) -> usize { ((m >> 16) & 15) as usize }
#[inline(always)]
fn m_is_ep(m: u32) -> bool { ((m >> 20) & 1) != 0 }
#[inline(always)]
fn m_is_castle(m: u32) -> bool { ((m >> 21) & 1) != 0 }
#[inline(always)]
fn m_is_dp(m: u32) -> bool { ((m >> 22) & 1) != 0 }

fn sq_to_uci(sq: usize) -> String {
    let f = (b'a' + (sq & 7) as u8) as char;
    let r = (b'8' - (sq >> 3) as u8) as char;
    let mut s = String::with_capacity(2);
    s.push(f);
    s.push(r);
    s
}

fn move_to_uci(m: u32) -> String {
    let mut s = sq_to_uci(m_from(m));
    s.push_str(&sq_to_uci(m_to(m)));
    s
}

#[derive(Clone)]
struct Position {
    bb: [u64; 13],
    occ: [u64; 2],
    board: [u8; 64],
    side: usize,
    castle: u8,
    ep_sq: i8,
    hash: u64,
    pawn_hash: u64,
    undo: [Undo; MAX_PLY + 8],
}

impl Position {
    fn empty() -> Self {
        Position {
            bb: [0; 13],
            occ: [0; 2],
            board: [0; 64],
            side: 0,
            castle: 0,
            ep_sq: -1,
            hash: 0,
            pawn_hash: 0,
            undo: [Undo::default(); MAX_PLY + 8],
        }
    }

    fn load_fen(&mut self, fen: &str, t: &Tables) -> bool {
        self.bb = [0; 13];
        self.occ = [0; 2];
        self.board = [0; 64];
        self.side = 0;
        self.castle = 0;
        self.ep_sq = -1;
        self.hash = 0;
        self.pawn_hash = 0;

        let parts: Vec<&str> = fen.split_whitespace().collect();
        if parts.is_empty() { return false; }

        let mut sq: usize = 0;
        for ch in parts[0].chars() {
            if ch == '/' { continue; }
            if let Some(d) = ch.to_digit(10) {
                sq += d as usize;
            } else if sq < 64 {
                let p = match ch {
                    'P' => WP, 'N' => WN, 'B' => WB, 'R' => WR, 'Q' => WQ, 'K' => WK,
                    'p' => BP, 'n' => BN, 'b' => BB, 'r' => BR, 'q' => BQ, 'k' => BK,
                    _ => EMPTY,
                };
                if p != EMPTY {
                    let bit = 1u64 << sq;
                    self.bb[p] |= bit;
                    self.occ[if p <= 6 { 0 } else { 1 }] |= bit;
                    self.board[sq] = p as u8;
                    self.hash ^= t.z_piece[p][sq];
                    if p == WP || p == BP { self.pawn_hash ^= t.z_piece[p][sq]; }
                }
                sq += 1;
            }
        }

        if parts.len() > 1 && parts[1] == "b" {
            self.side = 1;
            self.hash ^= t.z_side;
        }
        if parts.len() > 2 && parts[2] != "-" {
            for ch in parts[2].chars() {
                match ch {
                    'K' => self.castle |= 1,
                    'Q' => self.castle |= 2,
                    'k' => self.castle |= 4,
                    'q' => self.castle |= 8,
                    _ => {}
                }
            }
        }
        self.hash ^= t.z_castle[self.castle as usize];

        if parts.len() > 3 && parts[3] != "-" {
            let bytes = parts[3].as_bytes();
            if bytes.len() == 2 && (b'a'..=b'h').contains(&bytes[0]) && (b'1'..=b'8').contains(&bytes[1]) {
                let col = (bytes[0] - b'a') as usize;
                let row = (b'8' - bytes[1]) as usize;
                let ep = (row << 3) | col;
                self.ep_sq = ep as i8;
                self.hash ^= t.z_ep[ep];
            }
        }
        true
    }

    #[inline(always)]
    fn king_sq(&self, s: usize) -> usize {
        let kb = self.bb[if s == 0 { WK } else { BK }];
        if kb == 0 { 0 } else { kb.trailing_zeros() as usize }
    }

    #[inline(always)]
    fn is_attacked(&self, sq: usize, by_side: usize, t: &Tables) -> bool {
        let occ = self.occ[0] | self.occ[1];
        if by_side == 0 {
            if (t.pawn_atk[1][sq] & self.bb[WP]) != 0 { return true; }
            if (t.knight_atk[sq] & self.bb[WN]) != 0 { return true; }
            if (t.king_atk[sq] & self.bb[WK]) != 0 { return true; }
            if (t.bishop_attacks(sq, occ) & (self.bb[WB] | self.bb[WQ])) != 0 { return true; }
            if (t.rook_attacks(sq, occ) & (self.bb[WR] | self.bb[WQ])) != 0 { return true; }
        } else {
            if (t.pawn_atk[0][sq] & self.bb[BP]) != 0 { return true; }
            if (t.knight_atk[sq] & self.bb[BN]) != 0 { return true; }
            if (t.king_atk[sq] & self.bb[BK]) != 0 { return true; }
            if (t.bishop_attacks(sq, occ) & (self.bb[BB] | self.bb[BQ])) != 0 { return true; }
            if (t.rook_attacks(sq, occ) & (self.bb[BR] | self.bb[BQ])) != 0 { return true; }
        }
        false
    }

    #[inline(always)]
    fn all_attackers_to(&self, sq: usize, occ: u64, t: &Tables) -> u64 {
        (t.pawn_atk[1][sq] & self.bb[WP])
            | (t.pawn_atk[0][sq] & self.bb[BP])
            | (t.knight_atk[sq] & (self.bb[WN] | self.bb[BN]))
            | (t.king_atk[sq] & (self.bb[WK] | self.bb[BK]))
            | (t.bishop_attacks(sq, occ) & (self.bb[WB] | self.bb[BB] | self.bb[WQ] | self.bb[BQ]))
            | (t.rook_attacks(sq, occ) & (self.bb[WR] | self.bb[BR] | self.bb[WQ] | self.bb[BQ]))
    }

    // Static Exchange Evaluation (SEE) exato com descoberta de Raio-X via Bitboards
    fn see_capture(&self, from: usize, to: usize, t: &Tables) -> i32 {
        let mut cur_piece = self.board[from] as usize;
        let victim = self.board[to] as usize;
        if victim == EMPTY { return 0; }

        let mut gain = [0i32; 32];
        let mut d = 0usize;
        let mut stm = self.side;
        gain[0] = SEE_VAL[victim];

        let mut occ = (self.occ[0] | self.occ[1]) ^ (1u64 << from);
        let mut attackers = self.all_attackers_to(to, occ, t) & occ;
        let diag_sliders = self.bb[WB] | self.bb[BB] | self.bb[WQ] | self.bb[BQ];
        let orth_sliders = self.bb[WR] | self.bb[BR] | self.bb[WQ] | self.bb[BQ];

        loop {
            d += 1;
            if d >= 31 { break; }
            stm ^= 1;
            gain[d] = SEE_VAL[cur_piece] - gain[d - 1];
            if (-gain[d - 1]).max(gain[d]) < 0 { break; }

            let stm_atks = attackers & self.occ[stm];
            if stm_atks == 0 { break; }

            let base = if stm == 0 { WP } else { BP };
            let mut next_sq = 64usize;
            for offset in 0..6 {
                let p = base + offset;
                let subset = stm_atks & self.bb[p];
                if subset != 0 {
                    next_sq = subset.trailing_zeros() as usize;
                    cur_piece = p;
                    break;
                }
            }
            if next_sq >= 64 { break; }

            occ ^= 1u64 << next_sq;
            let pt = if cur_piece <= 6 { cur_piece } else { cur_piece - 6 };
            if pt == 1 || pt == 3 || pt == 5 {
                attackers |= t.bishop_attacks(to, occ) & diag_sliders;
            }
            if pt == 4 || pt == 5 {
                attackers |= t.rook_attacks(to, occ) & orth_sliders;
            }
            attackers &= occ;
        }

        while d > 1 {
            d -= 1;
            gain[d - 1] = -(-gain[d - 1]).max(gain[d]);
        }
        gain[0]
    }

    fn generate_moves(&self, captures_only: bool, t: &Tables, out: &mut [u32; 256]) -> usize {
        let mut len = 0usize;
        let us = self.side;
        let them = us ^ 1;
        let my_occ = self.occ[us];
        let enemy_occ = self.occ[them];
        let all_occ = my_occ | enemy_occ;

        macro_rules! push {
            ($m:expr) => {
                out[len] = $m;
                len += 1;
            };
        }

        // 1. Peões
        let mut pawns = self.bb[if us == 0 { WP } else { BP }];
        if us == 0 {
            while pawns != 0 {
                let sq = pawns.trailing_zeros() as usize;
                pawns &= pawns - 1;
                let r = sq >> 3;
                let up = sq - 8;
                if (all_occ & (1u64 << up)) == 0 {
                    if r == 1 {
                        push!(pack_move(sq, up, 0, WQ, 0, 0, 0));
                    } else if !captures_only {
                        push!(pack_move(sq, up, 0, 0, 0, 0, 0));
                        if r == 6 && (all_occ & (1u64 << (sq - 16))) == 0 {
                            push!(pack_move(sq, sq - 16, 0, 0, 0, 0, 1));
                        }
                    }
                }
                let mut caps = t.pawn_atk[0][sq] & enemy_occ;
                while caps != 0 {
                    let to = caps.trailing_zeros() as usize;
                    caps &= caps - 1;
                    let cap = self.board[to] as usize;
                    push!(pack_move(sq, to, cap, if r == 1 { WQ } else { 0 }, 0, 0, 0));
                }
                if self.ep_sq >= 0 && (t.pawn_atk[0][sq] & (1u64 << (self.ep_sq as usize))) != 0 {
                    push!(pack_move(sq, self.ep_sq as usize, BP, 0, 1, 0, 0));
                }
            }
        } else {
            while pawns != 0 {
                let sq = pawns.trailing_zeros() as usize;
                pawns &= pawns - 1;
                let r = sq >> 3;
                let dn = sq + 8;
                if (all_occ & (1u64 << dn)) == 0 {
                    if r == 6 {
                        push!(pack_move(sq, dn, 0, BQ, 0, 0, 0));
                    } else if !captures_only {
                        push!(pack_move(sq, dn, 0, 0, 0, 0, 0));
                        if r == 1 && (all_occ & (1u64 << (sq + 16))) == 0 {
                            push!(pack_move(sq, sq + 16, 0, 0, 0, 0, 1));
                        }
                    }
                }
                let mut caps = t.pawn_atk[1][sq] & enemy_occ;
                while caps != 0 {
                    let to = caps.trailing_zeros() as usize;
                    caps &= caps - 1;
                    let cap = self.board[to] as usize;
                    push!(pack_move(sq, to, cap, if r == 6 { BQ } else { 0 }, 0, 0, 0));
                }
                if self.ep_sq >= 0 && (t.pawn_atk[1][sq] & (1u64 << (self.ep_sq as usize))) != 0 {
                    push!(pack_move(sq, self.ep_sq as usize, WP, 0, 1, 0, 0));
                }
            }
        }

        let target_mask = if captures_only { enemy_occ } else { !my_occ };

        // 2. Cavalos
        let mut knights = self.bb[if us == 0 { WN } else { BN }];
        while knights != 0 {
            let sq = knights.trailing_zeros() as usize;
            knights &= knights - 1;
            let mut atk = t.knight_atk[sq] & target_mask;
            while atk != 0 {
                let to = atk.trailing_zeros() as usize;
                atk &= atk - 1;
                push!(pack_move(sq, to, self.board[to] as usize, 0, 0, 0, 0));
            }
        }

        // 3. Bispos
        let mut bishops = self.bb[if us == 0 { WB } else { BB }];
        while bishops != 0 {
            let sq = bishops.trailing_zeros() as usize;
            bishops &= bishops - 1;
            let mut atk = t.bishop_attacks(sq, all_occ) & target_mask;
            while atk != 0 {
                let to = atk.trailing_zeros() as usize;
                atk &= atk - 1;
                push!(pack_move(sq, to, self.board[to] as usize, 0, 0, 0, 0));
            }
        }

        // 4. Torres
        let mut rooks = self.bb[if us == 0 { WR } else { BR }];
        while rooks != 0 {
            let sq = rooks.trailing_zeros() as usize;
            rooks &= rooks - 1;
            let mut atk = t.rook_attacks(sq, all_occ) & target_mask;
            while atk != 0 {
                let to = atk.trailing_zeros() as usize;
                atk &= atk - 1;
                push!(pack_move(sq, to, self.board[to] as usize, 0, 0, 0, 0));
            }
        }

        // 5. Damas
        let mut queens = self.bb[if us == 0 { WQ } else { BQ }];
        while queens != 0 {
            let sq = queens.trailing_zeros() as usize;
            queens &= queens - 1;
            let mut atk = (t.bishop_attacks(sq, all_occ) | t.rook_attacks(sq, all_occ)) & target_mask;
            while atk != 0 {
                let to = atk.trailing_zeros() as usize;
                atk &= atk - 1;
                push!(pack_move(sq, to, self.board[to] as usize, 0, 0, 0, 0));
            }
        }

        // 6. Rei + Roque
        let ksq = self.king_sq(us);
        let mut katks = t.king_atk[ksq] & target_mask;
        while katks != 0 {
            let to = katks.trailing_zeros() as usize;
            katks &= katks - 1;
            push!(pack_move(ksq, to, self.board[to] as usize, 0, 0, 0, 0));
        }

        if !captures_only {
            if us == 0 && ksq == 60 {
                if (self.castle & 1) != 0
                    && (all_occ & ((1u64 << 61) | (1u64 << 62))) == 0
                    && !self.is_attacked(60, 1, t)
                    && !self.is_attacked(61, 1, t)
                    && !self.is_attacked(62, 1, t)
                {
                    push!(pack_move(60, 62, 0, 0, 0, 1, 0));
                }
                if (self.castle & 2) != 0
                    && (all_occ & ((1u64 << 57) | (1u64 << 58) | (1u64 << 59))) == 0
                    && !self.is_attacked(60, 1, t)
                    && !self.is_attacked(59, 1, t)
                    && !self.is_attacked(58, 1, t)
                {
                    push!(pack_move(60, 58, 0, 0, 0, 1, 0));
                }
            } else if us == 1 && ksq == 4 {
                if (self.castle & 4) != 0
                    && (all_occ & ((1u64 << 5) | (1u64 << 6))) == 0
                    && !self.is_attacked(4, 0, t)
                    && !self.is_attacked(5, 0, t)
                    && !self.is_attacked(6, 0, t)
                {
                    push!(pack_move(4, 6, 0, 0, 0, 1, 0));
                }
                if (self.castle & 8) != 0
                    && (all_occ & ((1u64 << 1) | (1u64 << 2) | (1u64 << 3))) == 0
                    && !self.is_attacked(4, 0, t)
                    && !self.is_attacked(3, 0, t)
                    && !self.is_attacked(2, 0, t)
                {
                    push!(pack_move(4, 2, 0, 0, 0, 1, 0));
                }
            }
        }

        len
    }

    fn make_move(&mut self, m: u32, ply: usize, t: &Tables) -> bool {
        self.undo[ply] = Undo {
            castle: self.castle,
            ep_sq: self.ep_sq,
            hash: self.hash,
            pawn_hash: self.pawn_hash,
        };

        let from = m_from(m);
        let to = m_to(m);
        let cap = m_cap(m);
        let promo = m_promo(m);
        let is_ep = m_is_ep(m);
        let is_castle = m_is_castle(m);
        let is_dp = m_is_dp(m);

        let us = self.side;
        let them = us ^ 1;
        let piece = self.board[from] as usize;
        let placed = if promo != 0 { promo } else { piece };
        let from_bit = 1u64 << from;
        let to_bit = 1u64 << to;

        if self.ep_sq >= 0 { self.hash ^= t.z_ep[self.ep_sq as usize]; }
        self.hash ^= t.z_castle[self.castle as usize];

        // Remove peça da origem
        self.bb[piece] ^= from_bit;
        self.occ[us] ^= from_bit;
        self.board[from] = EMPTY as u8;
        self.hash ^= t.z_piece[piece][from];
        if piece == WP || piece == BP { self.pawn_hash ^= t.z_piece[piece][from]; }

        // Remove peça capturada
        if is_ep {
            let cap_sq = if us == 0 { to + 8 } else { to - 8 };
            let cap_bit = 1u64 << cap_sq;
            let ep_pawn = if us == 0 { BP } else { WP };
            self.bb[ep_pawn] ^= cap_bit;
            self.occ[them] ^= cap_bit;
            self.board[cap_sq] = EMPTY as u8;
            self.hash ^= t.z_piece[ep_pawn][cap_sq];
            self.pawn_hash ^= t.z_piece[ep_pawn][cap_sq];
        } else if cap != EMPTY {
            self.bb[cap] ^= to_bit;
            self.occ[them] ^= to_bit;
            self.hash ^= t.z_piece[cap][to];
            if cap == WP || cap == BP { self.pawn_hash ^= t.z_piece[cap][to]; }
        }

        // Coloca peça no destino
        self.bb[placed] |= to_bit;
        self.occ[us] |= to_bit;
        self.board[to] = placed as u8;
        self.hash ^= t.z_piece[placed][to];
        if placed == WP || placed == BP { self.pawn_hash ^= t.z_piece[placed][to]; }

        if is_castle {
            let (rf, rt, rp) = match to {
                62 => (63, 61, WR),
                58 => (56, 59, WR),
                6 => (7, 5, BR),
                _ => (0, 3, BR),
            };
            let mask = (1u64 << rf) | (1u64 << rt);
            self.bb[rp] ^= mask;
            self.occ[us] ^= mask;
            self.board[rf] = EMPTY as u8;
            self.board[rt] = rp as u8;
            self.hash ^= t.z_piece[rp][rf] ^ t.z_piece[rp][rt];
        }

        self.castle &= t.castle_mask[from] & t.castle_mask[to];
        self.hash ^= t.z_castle[self.castle as usize];

        self.ep_sq = if is_dp { ((from + to) >> 1) as i8 } else { -1 };
        if self.ep_sq >= 0 { self.hash ^= t.z_ep[self.ep_sq as usize]; }

        self.side = them;
        self.hash ^= t.z_side;

        if self.is_attacked(self.king_sq(us), them, t) {
            self.unmake_move(m, ply);
            return false;
        }
        true
    }

    fn unmake_move(&mut self, m: u32, ply: usize) {
        let u = self.undo[ply];
        self.side ^= 1;
        self.castle = u.castle;
        self.ep_sq = u.ep_sq;
        self.hash = u.hash;
        self.pawn_hash = u.pawn_hash;

        let us = self.side;
        let them = us ^ 1;
        let from = m_from(m);
        let to = m_to(m);
        let cap = m_cap(m);
        let promo = m_promo(m);
        let is_ep = m_is_ep(m);
        let is_castle = m_is_castle(m);

        let placed = self.board[to] as usize;
        let orig_piece = if promo != 0 { if us == 0 { WP } else { BP } } else { placed };
        let from_bit = 1u64 << from;
        let to_bit = 1u64 << to;

        self.bb[placed] ^= to_bit;
        self.occ[us] ^= to_bit;

        self.bb[orig_piece] |= from_bit;
        self.occ[us] |= from_bit;
        self.board[from] = orig_piece as u8;

        if is_ep {
            self.board[to] = EMPTY as u8;
            let cap_sq = if us == 0 { to + 8 } else { to - 8 };
            let cap_bit = 1u64 << cap_sq;
            let ep_pawn = if us == 0 { BP } else { WP };
            self.bb[ep_pawn] |= cap_bit;
            self.occ[them] |= cap_bit;
            self.board[cap_sq] = ep_pawn as u8;
        } else if cap != EMPTY {
            self.bb[cap] |= to_bit;
            self.occ[them] |= to_bit;
            self.board[to] = cap as u8;
        } else {
            self.board[to] = EMPTY as u8;
        }

        if is_castle {
            let (rf, rt, rp) = match to {
                62 => (63, 61, WR),
                58 => (56, 59, WR),
                6 => (7, 5, BR),
                _ => (0, 3, BR),
            };
            let mask = (1u64 << rf) | (1u64 << rt);
            self.bb[rp] ^= mask;
            self.occ[us] ^= mask;
            self.board[rt] = EMPTY as u8;
            self.board[rf] = rp as u8;
        }
    }

    #[inline(always)]
    fn has_non_pawn_material(&self, s: usize) -> bool {
        if s == 0 {
            (self.bb[WN] | self.bb[WB] | self.bb[WR] | self.bb[WQ]) != 0
        } else {
            (self.bb[BN] | self.bb[BB] | self.bb[BR] | self.bb[BQ]) != 0
        }
    }
}

struct Engine {
    tables: Tables,
    pos: Position,
    search_tt: Vec<TTEntry>,
    eval_tt: Vec<TTEntry>,
    pawn_tt: Vec<PawnEntry>,
    corr_hist: Vec<[i32; 2]>,
    killers: [[u32; 2]; MAX_PLY + 4],
    counter_moves: [[u32; 64]; 13],
    history: [[i32; 64]; 13],
    static_evals: [i32; MAX_PLY + 4],
    rep_hashes: Vec<u64>,
    cached_style_id: u8,
    cur_style: StyleWeights,
    use_eval_tt: bool,
    root_side: usize,
    nodes: u64,
    start_ms: f64,
    time_limit_ms: f64,
    aborted: bool,
}

#[inline(always)]
fn now_ms() -> f64 {
    js_sys::Date::now()
}

impl Engine {
    fn new() -> Self {
        Engine {
            tables: Tables::new(),
            pos: Position::empty(),
            search_tt: vec![TTEntry::default(); 1 << TT_SEARCH_BITS],
            eval_tt: vec![TTEntry::default(); 1 << TT_EVAL_BITS],
            pawn_tt: vec![PawnEntry::default(); PAWN_TT_SIZE],
            corr_hist: vec![[0; 2]; CORR_SIZE],
            killers: [[0; 2]; MAX_PLY + 4],
            counter_moves: [[0; 64]; 13],
            history: [[0; 64]; 13],
            static_evals: [0; MAX_PLY + 4],
            rep_hashes: Vec::with_capacity(512),
            cached_style_id: 0,
            cur_style: STYLE_BALANCED,
            use_eval_tt: false,
            root_side: 0,
            nodes: 0,
            start_ms: 0.0,
            time_limit_ms: 0.0,
            aborted: false,
        }
    }

    fn clear_all_tt(&mut self) {
        for e in &mut self.search_tt { e.flag = TT_NONE; }
        for e in &mut self.eval_tt { e.flag = TT_NONE; }
        for e in &mut self.pawn_tt { e.key = 0; }
        for c in &mut self.corr_hist { *c = [0, 0]; }
        self.history = [[0; 64]; 13];
        self.counter_moves = [[0; 64]; 13];
    }

    fn clear_search_tt(&mut self) {
        for e in &mut self.search_tt { e.flag = TT_NONE; }
        for c in &mut self.corr_hist { *c = [0, 0]; }
        self.history = [[0; 64]; 13];
        self.counter_moves = [[0; 64]; 13];
    }

    #[inline(always)]
    fn update_history(&mut self, piece: usize, to: usize, bonus: i32) {
        let clamped = bonus.clamp(-MAX_HISTORY, MAX_HISTORY);
        let h = &mut self.history[piece][to];
        *h += clamped - (*h * clamped.abs()) / MAX_HISTORY;
    }

    #[inline(always)]
    fn update_corr_hist(&mut self, s: usize, pawn_hash: u64, diff: i32, depth: i32) {
        let idx = (pawn_hash as usize) & (CORR_SIZE - 1);
        let weight = (depth + 1).min(12);
        let entry = &mut self.corr_hist[idx][s];
        let scaled = (diff * 256).clamp(-40_000, 40_000);
        *entry = (*entry * (256 - weight * 8) + scaled * (weight * 8)) / 256;
        *entry = (*entry).clamp(-32_000, 32_000);
    }

    #[inline(always)]
    fn correct_eval(&self, raw: i32, s: usize, pawn_hash: u64) -> i32 {
        let idx = (pawn_hash as usize) & (CORR_SIZE - 1);
        let adj = self.corr_hist[idx][s] / 256;
        (raw + adj).clamp(-MATE + 500, MATE - 500)
    }

    // Avaliação de Peões com Cache (Pawn Hash Table)
    fn probe_pawns(&mut self) -> PawnEntry {
        let key = self.pos.pawn_hash;
        let idx = (key as usize) & (PAWN_TT_SIZE - 1);
        let cached = self.pawn_tt[idx];
        if cached.key == key && key != 0 {
            return cached;
        }

        let t = &self.tables;
        let wp = self.pos.bb[WP];
        let bp = self.pos.bb[BP];
        let wp_atk = ((wp & !FILE_A) >> 9) | ((wp & !FILE_H) >> 7);
        let bp_atk = ((bp & !FILE_A) << 7) | ((bp & !FILE_H) << 9);

        let mut s_mg = 0i32;
        let mut s_eg = 0i32;
        let mut p_mg = 0i32;
        let mut p_eg = 0i32;
        let mut space_mg = 0i32;
        let mut w_passed = 0u64;
        let mut b_passed = 0u64;

        // Dobrados & Isolados por coluna
        for f in 0..8 {
            let fm = t.file_mask[f];
            let wc = (wp & fm).count_ones() as i32;
            let bc = (bp & fm).count_ones() as i32;
            if wc > 1 { s_mg -= 12 * (wc - 1); s_eg -= 18 * (wc - 1); }
            if bc > 1 { s_mg += 12 * (bc - 1); s_eg += 18 * (bc - 1); }
            if wc > 0 && (wp & t.adj_files[f]) == 0 { s_mg -= 13; s_eg -= 17; }
            if bc > 0 && (bp & t.adj_files[f]) == 0 { s_mg += 13; s_eg += 17; }
        }

        // Peões Brancos: cadeias, espaço central e passados
        let mut b_wp = wp;
        while b_wp != 0 {
            let sq = b_wp.trailing_zeros() as usize;
            b_wp &= b_wp - 1;
            let bit = 1u64 << sq;
            let r = sq >> 3;
            let f = sq & 7;
            if (wp_atk & bit) != 0 { s_mg += 7; s_eg += 6; }
            if (3..=4).contains(&r) && (2..=5).contains(&f) {
                space_mg += if f == 3 || f == 4 { 10 } else { 5 };
            }
            if (t.passed_mask[0][sq] & bp) == 0 {
                w_passed |= bit;
                let rank = 7 - r;
                p_mg += PASSED_MG[rank];
                p_eg += PASSED_EG[rank];
                if (wp_atk & bit) != 0 { p_mg += 10; p_eg += 18; }
            }
        }

        // Peões Pretos
        let mut b_bp = bp;
        while b_bp != 0 {
            let sq = b_bp.trailing_zeros() as usize;
            b_bp &= b_bp - 1;
            let bit = 1u64 << sq;
            let r = sq >> 3;
            let f = sq & 7;
            if (bp_atk & bit) != 0 { s_mg -= 7; s_eg -= 6; }
            if (3..=4).contains(&r) && (2..=5).contains(&f) {
                space_mg -= if f == 3 || f == 4 { 10 } else { 5 };
            }
            if (t.passed_mask[1][sq] & wp) == 0 {
                b_passed |= bit;
                p_mg -= PASSED_MG[r];
                p_eg -= PASSED_EG[r];
                if (bp_atk & bit) != 0 { p_mg -= 10; p_eg -= 18; }
            }
        }

        // Controle das 4 casas centrais (d5=27, e5=28, d4=35, e4=36)
        const CENTER4: u64 = (1u64 << 27) | (1u64 << 28) | (1u64 << 35) | (1u64 << 36);
        space_mg += ((wp_atk & CENTER4).count_ones() as i32 - (bp_atk & CENTER4).count_ones() as i32) * 7;

        let entry = PawnEntry {
            key,
            struct_mg: s_mg as i16,
            struct_eg: s_eg as i16,
            pass_mg: p_mg as i16,
            pass_eg: p_eg as i16,
            space_mg: space_mg as i16,
            w_passed,
            b_passed,
        };
        if key != 0 { self.pawn_tt[idx] = entry; }
        entry
    }

    // Avaliação Bitboard Completa (PeSTO + Pawn Hash + Mobilidade Segura + King Zone + Outposts + Mop-Up)
    fn evaluate(&mut self) -> i32 {
        let pe = self.probe_pawns();
        let st = self.cur_style;
        let t = &self.tables;
        let pos = &self.pos;

        let wp = pos.bb[WP];
        let bp = pos.bb[BP];
        let wp_atk = ((wp & !FILE_A) >> 9) | ((wp & !FILE_H) >> 7);
        let bp_atk = ((bp & !FILE_A) << 7) | ((bp & !FILE_H) << 9);
        let all_occ = pos.occ[0] | pos.occ[1];
        let w_safe = !pos.occ[0] & !bp_atk;
        let b_safe = !pos.occ[1] & !wp_atk;

        let mut mg = 0i32;
        let mut eg = 0i32;
        let mut phase = 0i32;

        // Material + PeSTO PST
        for p in 1..=6 {
            let mut bb = pos.bb[p];
            phase += PHASE_INC[p] * bb.count_ones() as i32;
            while bb != 0 {
                let sq = bb.trailing_zeros() as usize;
                bb &= bb - 1;
                mg += t.mg_table[p][sq];
                eg += t.eg_table[p][sq];
            }
        }
        for p in 7..=12 {
            let mut bb = pos.bb[p];
            phase += PHASE_INC[p] * bb.count_ones() as i32;
            while bb != 0 {
                let sq = bb.trailing_zeros() as usize;
                bb &= bb - 1;
                mg -= t.mg_table[p][sq];
                eg -= t.eg_table[p][sq];
            }
        }

        // Par de Bispos
        let wb_cnt = pos.bb[WB].count_ones();
        let bb_cnt = pos.bb[BB].count_ones();
        if wb_cnt >= 2 { mg += (32 * st.bishop_pair) / 100; eg += (48 * st.bishop_pair) / 100; }
        if bb_cnt >= 2 { mg -= (32 * st.bishop_pair) / 100; eg -= (48 * st.bishop_pair) / 100; }

        let wksq = pos.king_sq(0);
        let bksq = pos.king_sq(1);
        let w_kz = t.king_zone[0][wksq];
        let b_kz = t.king_zone[1][bksq];

        let mut mob_mg = 0i32;
        let mut mob_eg = 0i32;
        let mut out_mg = 0i32;
        let mut out_eg = 0i32;
        let mut rook_mg = 0i32;
        let mut rook_eg = 0i32;
        let mut struct_mg = pe.struct_mg as i32;
        let mut struct_eg = pe.struct_eg as i32;
        let mut pass_mg = pe.pass_mg as i32;
        let mut pass_eg = pe.pass_eg as i32;

        // Bônus dinâmico para peões passados com caminho livre à frente
        let mut w_pass_bb = pe.w_passed;
        while w_pass_bb != 0 {
            let sq = w_pass_bb.trailing_zeros() as usize;
            w_pass_bb &= w_pass_bb - 1;
            if sq >= 8 && (all_occ & (1u64 << (sq - 8))) == 0 { pass_eg += 12; }
        }
        let mut b_pass_bb = pe.b_passed;
        while b_pass_bb != 0 {
            let sq = b_pass_bb.trailing_zeros() as usize;
            b_pass_bb &= b_pass_bb - 1;
            if sq < 56 && (all_occ & (1u64 << (sq + 8))) == 0 { pass_eg -= 12; }
        }

        let mut w_atk_cnt = 0i32;
        let mut w_atk_units = 0i32;
        let mut b_atk_cnt = 0i32;
        let mut b_atk_units = 0i32;

        // Cavalos Brancos
        let mut bb = pos.bb[WN];
        while bb != 0 {
            let sq = bb.trailing_zeros() as usize;
            bb &= bb - 1;
            let atk = t.knight_atk[sq];
            let mob = (atk & w_safe).count_ones() as i32;
            mob_mg += (mob - 4) * 4;
            mob_eg += (mob - 4) * 4;
            let kz = (atk & b_kz).count_ones() as i32;
            if kz > 0 { w_atk_cnt += 1; w_atk_units += 2 * kz.min(2); }
            let r = sq >> 3;
            let f = sq & 7;
            if (2..=4).contains(&r) && (1..=6).contains(&f) && (t.outpost_mask[0][sq] & bp) == 0 {
                let b_val = if (wp_atk & (1u64 << sq)) != 0 { 28 } else { 12 };
                out_mg += b_val;
                out_eg += b_val >> 1;
            }
        }

        // Bispos Brancos
        bb = pos.bb[WB];
        while bb != 0 {
            let sq = bb.trailing_zeros() as usize;
            bb &= bb - 1;
            let atk = t.bishop_attacks(sq, all_occ);
            let mob = (atk & w_safe).count_ones() as i32;
            mob_mg += (mob - 6) * 5;
            mob_eg += (mob - 6) * 5;
            let kz = (atk & b_kz).count_ones() as i32;
            if kz > 0 { w_atk_cnt += 1; w_atk_units += 2 * kz.min(2); }
            if wb_cnt == 1 {
                let same = if ((1u64 << sq) & LIGHT_SQUARES) != 0 {
                    (wp & LIGHT_SQUARES).count_ones() as i32
                } else {
                    (wp & DARK_SQUARES).count_ones() as i32
                };
                struct_mg -= same * 3;
                struct_eg -= same * 4;
            }
        }

        // Torres Brancas
        bb = pos.bb[WR];
        while bb != 0 {
            let sq = bb.trailing_zeros() as usize;
            bb &= bb - 1;
            let atk = t.rook_attacks(sq, all_occ);
            let mob = (atk & !pos.occ[0]).count_ones() as i32;
            mob_mg += (mob - 7) * 3;
            mob_eg += (mob - 7) * 4;
            let kz = (atk & b_kz).count_ones() as i32;
            if kz > 0 { w_atk_cnt += 1; w_atk_units += 3 * kz.min(2); }
            let f = sq & 7;
            if (wp & t.file_mask[f]) == 0 {
                rook_mg += if (bp & t.file_mask[f]) == 0 { 24 } else { 12 };
                rook_eg += 12;
            }
            if (sq >> 3) == 1 { rook_mg += 22; rook_eg += 36; }
        }

        // Damas Brancas
        bb = pos.bb[WQ];
        while bb != 0 {
            let sq = bb.trailing_zeros() as usize;
            bb &= bb - 1;
            let atk = t.bishop_attacks(sq, all_occ) | t.rook_attacks(sq, all_occ);
            let mob = (atk & w_safe).count_ones() as i32;
            mob_mg += (mob - 14) * 2;
            mob_eg += (mob - 14) * 3;
            let kz = (atk & b_kz).count_ones() as i32;
            if kz > 0 { w_atk_cnt += 1; w_atk_units += 5 * kz.min(2); }
        }

        // Cavalos Pretos
        bb = pos.bb[BN];
        while bb != 0 {
            let sq = bb.trailing_zeros() as usize;
            bb &= bb - 1;
            let atk = t.knight_atk[sq];
            let mob = (atk & b_safe).count_ones() as i32;
            mob_mg -= (mob - 4) * 4;
            mob_eg -= (mob - 4) * 4;
            let kz = (atk & w_kz).count_ones() as i32;
            if kz > 0 { b_atk_cnt += 1; b_atk_units += 2 * kz.min(2); }
            let r = sq >> 3;
            let f = sq & 7;
            if (3..=5).contains(&r) && (1..=6).contains(&f) && (t.outpost_mask[1][sq] & wp) == 0 {
                let b_val = if (bp_atk & (1u64 << sq)) != 0 { 28 } else { 12 };
                out_mg -= b_val;
                out_eg -= b_val >> 1;
            }
        }

        // Bispos Pretos
        bb = pos.bb[BB];
        while bb != 0 {
            let sq = bb.trailing_zeros() as usize;
            bb &= bb - 1;
            let atk = t.bishop_attacks(sq, all_occ);
            let mob = (atk & b_safe).count_ones() as i32;
            mob_mg -= (mob - 6) * 5;
            mob_eg -= (mob - 6) * 5;
            let kz = (atk & w_kz).count_ones() as i32;
            if kz > 0 { b_atk_cnt += 1; b_atk_units += 2 * kz.min(2); }
            if bb_cnt == 1 {
                let same = if ((1u64 << sq) & LIGHT_SQUARES) != 0 {
                    (bp & LIGHT_SQUARES).count_ones() as i32
                } else {
                    (bp & DARK_SQUARES).count_ones() as i32
                };
                struct_mg += same * 3;
                struct_eg += same * 4;
            }
        }

        // Torres Pretas
        bb = pos.bb[BR];
        while bb != 0 {
            let sq = bb.trailing_zeros() as usize;
            bb &= bb - 1;
            let atk = t.rook_attacks(sq, all_occ);
            let mob = (atk & !pos.occ[1]).count_ones() as i32;
            mob_mg -= (mob - 7) * 3;
            mob_eg -= (mob - 7) * 4;
            let kz = (atk & w_kz).count_ones() as i32;
            if kz > 0 { b_atk_cnt += 1; b_atk_units += 3 * kz.min(2); }
            let f = sq & 7;
            if (bp & t.file_mask[f]) == 0 {
                rook_mg -= if (wp & t.file_mask[f]) == 0 { 24 } else { 12 };
                rook_eg -= 12;
            }
            if (sq >> 3) == 6 { rook_mg -= 22; rook_eg -= 36; }
        }

        // Damas Pretas
        bb = pos.bb[BQ];
        while bb != 0 {
            let sq = bb.trailing_zeros() as usize;
            bb &= bb - 1;
            let atk = t.bishop_attacks(sq, all_occ) | t.rook_attacks(sq, all_occ);
            let mob = (atk & b_safe).count_ones() as i32;
            mob_mg -= (mob - 14) * 2;
            mob_eg -= (mob - 14) * 3;
            let kz = (atk & w_kz).count_ones() as i32;
            if kz > 0 { b_atk_cnt += 1; b_atk_units += 5 * kz.min(2); }
        }

        // Segurança do Rei + Escudo + Tempestade de Peões
        let wkr = wksq >> 3;
        let wkc = wksq & 7;
        let bkr = bksq >> 3;
        let bkc = bksq & 7;
        let mut shield_mg = 0i32;
        let mut storm_mg = 0i32;

        if phase > 6 {
            if wkr == 7 {
                if wkc >= 5 {
                    if pos.board[53] as usize == WP { shield_mg += 12; } else if pos.board[45] as usize == WP { shield_mg += 6; }
                    if pos.board[54] as usize == WP { shield_mg += 18; } else if pos.board[46] as usize == WP { shield_mg += 8; } else { shield_mg -= 20; }
                    if pos.board[55] as usize == WP { shield_mg += 12; } else if pos.board[47] as usize == WP { shield_mg += 6; }
                } else if wkc <= 2 {
                    if pos.board[48] as usize == WP { shield_mg += 12; } else if pos.board[40] as usize == WP { shield_mg += 6; }
                    if pos.board[49] as usize == WP { shield_mg += 18; } else if pos.board[41] as usize == WP { shield_mg += 8; } else { shield_mg -= 20; }
                    if pos.board[50] as usize == WP { shield_mg += 12; } else if pos.board[42] as usize == WP { shield_mg += 6; }
                }
            }
            if bkr == 0 {
                if bkc >= 5 {
                    if pos.board[13] as usize == BP { shield_mg -= 12; } else if pos.board[21] as usize == BP { shield_mg -= 6; }
                    if pos.board[14] as usize == BP { shield_mg -= 18; } else if pos.board[22] as usize == BP { shield_mg -= 8; } else { shield_mg += 20; }
                    if pos.board[15] as usize == BP { shield_mg -= 12; } else if pos.board[23] as usize == BP { shield_mg -= 6; }
                } else if bkc <= 2 {
                    if pos.board[8] as usize == BP { shield_mg -= 12; } else if pos.board[16] as usize == BP { shield_mg -= 6; }
                    if pos.board[9] as usize == BP { shield_mg -= 18; } else if pos.board[17] as usize == BP { shield_mg -= 8; } else { shield_mg += 20; }
                    if pos.board[10] as usize == BP { shield_mg -= 12; } else if pos.board[18] as usize == BP { shield_mg -= 6; }
                }
            }

            for df in -1i32..=1 {
                let wf = wkc as i32 + df;
                if (0..8).contains(&wf) {
                    let fm = t.file_mask[wf as usize];
                    if (wp & fm) == 0 { shield_mg -= if (bp & fm) == 0 { 18 } else { 10 }; }
                }
                let bf = bkc as i32 + df;
                if (0..8).contains(&bf) {
                    let fm = t.file_mask[bf as usize];
                    if (bp & fm) == 0 { shield_mg += if (wp & fm) == 0 { 18 } else { 10 }; }
                }
            }

            if st.pawn_storm > 10 && (wkc as i32 - bkc as i32).abs() >= 3 {
                let b_start = bkc.saturating_sub(1);
                let b_end = (bkc + 1).min(7);
                for f in b_start..=b_end {
                    let fp = wp & t.file_mask[f];
                    if fp != 0 {
                        let top_r = (fp.trailing_zeros() as usize) >> 3;
                        if top_r <= 4 { storm_mg += (5 - top_r as i32) * 9; }
                    }
                }
                let w_start = wkc.saturating_sub(1);
                let w_end = (wkc + 1).min(7);
                for f in w_start..=w_end {
                    let fp = bp & t.file_mask[f];
                    if fp != 0 {
                        let bot_r = (63 - fp.leading_zeros() as usize) >> 3;
                        if bot_r >= 3 { storm_mg -= (bot_r as i32 - 2) * 9; }
                    }
                }
            }
        }

        let mut king_atk_mg = 0i32;
        if w_atk_cnt >= 2 || (pos.bb[WQ] != 0 && w_atk_units >= 6) {
            let mut d = t.king_danger[w_atk_units.min(63) as usize];
            if pos.bb[WQ] == 0 { d >>= 1; }
            king_atk_mg += d;
        }
        if b_atk_cnt >= 2 || (pos.bb[BQ] != 0 && b_atk_units >= 6) {
            let mut d = t.king_danger[b_atk_units.min(63) as usize];
            if pos.bb[BQ] == 0 { d >>= 1; }
            king_atk_mg -= d;
        }

        mg += (mob_mg * st.mobility
            + king_atk_mg * st.king_attack
            + shield_mg * st.king_shield
            + struct_mg * st.pawn_struct
            + pass_mg * st.passed_pawn
            + out_mg * st.outpost
            + rook_mg * st.rook_activity
            + (pe.space_mg as i32) * st.center_space
            + storm_mg * st.pawn_storm)
            / 100;

        eg += (mob_eg * st.mobility
            + struct_eg * st.pawn_struct
            + pass_eg * st.passed_pawn
            + out_eg * st.outpost
            + rook_eg * st.rook_activity)
            / 100;

        // Mop-Up Evaluation em finais ganhos
        if phase <= 6 && eg.abs() > 250 {
            let kdist = (wkr as i32 - bkr as i32).abs() + (wkc as i32 - bkc as i32).abs();
            if eg > 250 {
                let bc = (3 - bkr as i32).max(bkr as i32 - 4) + (3 - bkc as i32).max(bkc as i32 - 4);
                eg += bc * 13 + (14 - kdist) * 5;
            } else {
                let wc = (3 - wkr as i32).max(wkr as i32 - 4) + (3 - wkc as i32).max(wkc as i32 - 4);
                eg -= wc * 13 + (14 - kdist) * 5;
            }
        }

        let p = phase.min(24);
        let tapered = (mg * p + eg * (24 - p)) / 24;
        let stm_score = if pos.side == 0 { tapered } else { -tapered } + st.tempo;

        if self.use_eval_tt {
            stm_score
        } else {
            self.correct_eval(stm_score, pos.side, pos.pawn_hash)
        }
    }

    #[inline(always)]
    fn score_move(&self, m: u32, tt_m: u32, ply: usize, counter_m: u32) -> i32 {
        if m == tt_m { return 10_000_000; }
        let cap = m_cap(m);
        let promo = m_promo(m);
        if cap != EMPTY {
            let from = m_from(m);
            let to = m_to(m);
            let attacker = self.pos.board[from] as usize;
            let mvv = MVV_VAL[cap] * 10 - MVV_VAL[attacker];
            if !m_is_ep(m) && promo == 0 && SEE_VAL[attacker] > SEE_VAL[cap] {
                let s = self.pos.see_capture(from, to, &self.tables);
                return if s >= 0 { 1_000_000 + mvv + s } else { -100_000 + s };
            }
            return 1_000_000 + mvv;
        }
        if promo != 0 { return 900_000 + MVV_VAL[promo]; }
        if m == self.killers[ply][0] { return 800_000; }
        if m == self.killers[ply][1] { return 750_000; }
        if counter_m != 0 && m == counter_m { return 700_000; }
        let p = self.pos.board[m_from(m)] as usize;
        self.history[p][m_to(m)]
    }

    #[inline(always)]
    fn pick_next(moves: &mut [u32; 256], scores: &mut [i32; 256], len: usize, start: usize) -> (u32, i32) {
        let mut best_i = start;
        let mut best_s = scores[start];
        for i in (start + 1)..len {
            if scores[i] > best_s {
                best_s = scores[i];
                best_i = i;
            }
        }
        if best_i != start {
            moves.swap(start, best_i);
            scores.swap(start, best_i);
        }
        (moves[start], scores[start])
    }

    #[inline(always)]
    fn is_repetition(&self) -> bool {
        let h = self.pos.hash;
        let n = self.rep_hashes.len();
        if n < 2 { return false; }
        let mut i = n as isize - 2;
        while i >= 0 {
            if self.rep_hashes[i as usize] == h { return true; }
            i -= 2;
        }
        false
    }

    #[inline(always)]
    fn check_time(&mut self) -> bool {
        self.nodes += 1;
        if (self.nodes & 2047) == 0 && (now_ms() - self.start_ms) >= self.time_limit_ms {
            self.aborted = true;
        }
        self.aborted
    }

    fn quiescence(&mut self, mut alpha: i32, beta: i32, ply: usize) -> i32 {
        if self.check_time() { return 0; }

        let stand_pat = self.evaluate();
        if ply >= MAX_PLY - 1 { return stand_pat; }
        if stand_pat >= beta { return beta; }
        if stand_pat > alpha { alpha = stand_pat; }

        let mut moves = [0u32; 256];
        let len = self.pos.generate_moves(true, &self.tables, &mut moves);
        let mut scores = [0i32; 256];
        for i in 0..len {
            scores[i] = self.score_move(moves[i], 0, ply, 0);
        }

        for i in 0..len {
            let (m, sc) = Self::pick_next(&mut moves, &mut scores, len, i);
            let cap = m_cap(m);
            let promo = m_promo(m);

            if promo == 0 && stand_pat + MVV_VAL[cap] + 220 < alpha { continue; }
            if cap != EMPTY && promo == 0 && !m_is_ep(m) && sc < -50 { continue; }

            if !self.pos.make_move(m, ply, &self.tables) { continue; }
            let score = -self.quiescence(-beta, -alpha, ply + 1);
            self.pos.unmake_move(m, ply);

            if self.aborted { return 0; }
            if score >= beta { return beta; }
            if score > alpha { alpha = score; }
        }
        alpha
    }

    fn negamax(
        &mut self,
        mut depth: i32,
        mut alpha: i32,
        mut beta: i32,
        ply: usize,
        allow_null: bool,
        prev_p: usize,
        prev_to: usize,
    ) -> i32 {
        if self.check_time() { return 0; }

        if ply > 0 && self.is_repetition() {
            return if self.pos.side == self.root_side {
                -self.cur_style.contempt
            } else {
                self.cur_style.contempt
            };
        }

        let in_check = self.pos.is_attacked(self.pos.king_sq(self.pos.side), self.pos.side ^ 1, &self.tables);
        if in_check && ply < MAX_PLY - 4 { depth += 1; }

        if depth <= 0 || ply >= MAX_PLY - 1 {
            return self.quiescence(alpha, beta, ply);
        }

        let orig_alpha = alpha;
        let is_pv = (beta - alpha) > 1;
        let hash = self.pos.hash;

        let mut tt_m = 0u32;
        let tt_hit = {
            let tt = if self.use_eval_tt { &self.eval_tt } else { &self.search_tt };
            let idx = (hash as usize) & (tt.len() - 1);
            tt[idx]
        };

        if tt_hit.flag != TT_NONE && tt_hit.key == hash {
            tt_m = tt_hit.mv;
            if (tt_hit.depth as i32) >= depth && ply > 0 && !is_pv {
                let mut s = tt_hit.score as i32;
                if s > MATE - 100 { s -= ply as i32; }
                else if s < -MATE + 100 { s += ply as i32; }
                match tt_hit.flag {
                    TT_EXACT => return s,
                    TT_LOWER => if s > alpha { alpha = s; },
                    TT_UPPER => if s < beta { beta = s; },
                    _ => {}
                }
                if alpha >= beta { return s; }
            }
        }

        // Avaliação estática + Improving Heuristic
        let static_eval = if in_check { -INF } else { self.evaluate() };
        self.static_evals[ply] = static_eval;
        let improving = !in_check && ply >= 2 && self.static_evals[ply - 2] != -INF && static_eval > self.static_evals[ply - 2];

        // Reverse Futility Pruning seguro (calibrado para não criar cegueira tática)
        if !is_pv && !in_check && depth <= 3 && ply > 0 && beta.abs() < MATE - 100 {
            let margin = depth * if improving { 125 } else { 150 };
            if static_eval - margin >= beta {
                return static_eval;
            }
        }

        // Null Move Pruning
        if allow_null && !is_pv && !in_check && depth >= 3 && ply > 0 && self.pos.has_non_pawn_material(self.pos.side) {
            let saved_ep = self.pos.ep_sq;
            let saved_hash = self.pos.hash;
            if self.pos.ep_sq >= 0 {
                self.pos.hash ^= self.tables.z_ep[self.pos.ep_sq as usize];
                self.pos.ep_sq = -1;
            }
            self.pos.side ^= 1;
            self.pos.hash ^= self.tables.z_side;

            let r = 2 + depth / 6;
            let null_score = -self.negamax(depth - 1 - r, -beta, -beta + 1, ply + 1, false, 0, 0);

            self.pos.side ^= 1;
            self.pos.ep_sq = saved_ep;
            self.pos.hash = saved_hash;

            if self.aborted { return 0; }
            if null_score >= beta && null_score < MATE - 100 {
                return beta;
            }
        }

        let counter_m = if prev_p != 0 { self.counter_moves[prev_p][prev_to] } else { 0 };
        let mut moves = [0u32; 256];
        let len = self.pos.generate_moves(false, &self.tables, &mut moves);
        let mut scores = [0i32; 256];
        for i in 0..len {
            scores[i] = self.score_move(moves[i], tt_m, ply, counter_m);
        }

        let mut legal_moves = 0usize;
        let mut best_score = -INF;
        let mut best_m = 0u32;
        let mut quiets = [(0usize, 0usize); 64];
        let mut q_cnt = 0usize;

        self.rep_hashes.push(hash);

        for i in 0..len {
            let (m, sc) = Self::pick_next(&mut moves, &mut scores, len, i);
            let cap = m_cap(m);
            let promo = m_promo(m);
            let is_quiet = cap == EMPTY && promo == 0;
            let mp = self.pos.board[m_from(m)] as usize;
            let mto = m_to(m);

            if !self.pos.make_move(m, ply, &self.tables) { continue; }
            legal_moves += 1;

            let score;
            if legal_moves == 1 {
                score = -self.negamax(depth - 1, -beta, -alpha, ply + 1, true, mp, mto);
            } else {
                let mut reduction = 0i32;
                if depth >= 3 && legal_moves >= 4 && !in_check && is_quiet {
                    let gives_check = self.pos.is_attacked(self.pos.king_sq(self.pos.side), self.pos.side ^ 1, &self.tables);
                    if !gives_check {
                        let d_idx = (depth as usize).min(63);
                        let m_idx = legal_moves.min(63);
                        reduction = self.tables.lmr[d_idx][m_idx];
                        if is_pv && reduction > 0 { reduction -= 1; }
                        if improving && reduction > 0 { reduction -= 1; }
                        if sc >= 700_000 && reduction > 0 { reduction -= 1; }
                        reduction = reduction.clamp(0, depth - 2);
                    }
                }

                let mut s = -self.negamax(depth - 1 - reduction, -alpha - 1, -alpha, ply + 1, true, mp, mto);
                if s > alpha && reduction > 0 {
                    s = -self.negamax(depth - 1, -alpha - 1, -alpha, ply + 1, true, mp, mto);
                }
                if s > alpha && s < beta {
                    s = -self.negamax(depth - 1, -beta, -alpha, ply + 1, true, mp, mto);
                }
                score = s;
            }

            self.pos.unmake_move(m, ply);

            if self.aborted {
                self.rep_hashes.pop();
                return 0;
            }

            if score > best_score {
                best_score = score;
                best_m = m;
                if score > alpha {
                    alpha = score;
                    if alpha >= beta {
                        if is_quiet {
                            if m != self.killers[ply][0] {
                                self.killers[ply][1] = self.killers[ply][0];
                                self.killers[ply][0] = m;
                            }
                            if prev_p != 0 { self.counter_moves[prev_p][prev_to] = m; }

                            let bonus = (depth * depth * 32).min(2048);
                            self.update_history(mp, mto, bonus);
                            for &(qp, qto) in &quiets[..q_cnt] {
                                self.update_history(qp, qto, -bonus);
                            }
                        }
                        break;
                    }
                }
            }

            if is_quiet && q_cnt < 64 {
                quiets[q_cnt] = (mp, mto);
                q_cnt += 1;
            }
        }

        self.rep_hashes.pop();

        if legal_moves == 0 {
            return if in_check { -MATE + ply as i32 } else { 0 };
        }

        let flag = if best_score <= orig_alpha {
            TT_UPPER
        } else if best_score >= beta {
            TT_LOWER
        } else {
            TT_EXACT
        };

        // Atualiza Correction History quando o resultado não veio de captura/mate
        if !self.use_eval_tt
            && !in_check
            && (best_m == 0 || (m_cap(best_m) == EMPTY && m_promo(best_m) == 0))
            && best_score.abs() < MATE - 500
            && static_eval != -INF
        {
            let valid_update = match flag {
                TT_EXACT => true,
                TT_LOWER => best_score > static_eval,
                TT_UPPER => best_score < static_eval,
                _ => false,
            };
            if valid_update {
                self.update_corr_hist(self.pos.side, self.pos.pawn_hash, best_score - static_eval, depth);
            }
        }

        let mut store_score = best_score;
        if store_score > MATE - 100 { store_score += ply as i32; }
        else if store_score < -MATE + 100 { store_score -= ply as i32; }

        let tt = if self.use_eval_tt { &mut self.eval_tt } else { &mut self.search_tt };
        let idx = (hash as usize) & (tt.len() - 1);
        tt[idx] = TTEntry {
            key: hash,
            mv: best_m,
            score: store_score as i16,
            depth: depth as i8,
            flag,
        };

        best_score
    }

    fn populate_rep_from_history(&mut self, uci_history: &str) {
        self.rep_hashes.clear();
        if uci_history.trim().is_empty() { return; }

        let mut sim = Position::empty();
        sim.load_fen("rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1", &self.tables);
        let mut hashes = Vec::with_capacity(128);
        let mut moves = [0u32; 256];

        for uci in uci_history.split_whitespace() {
            hashes.push(sim.hash);
            let len = sim.generate_moves(false, &self.tables, &mut moves);
            let mut applied = false;
            for i in 0..len {
                let m = moves[i];
                if move_to_uci(m) == uci {
                    if sim.make_move(m, 0, &self.tables) {
                        applied = true;
                        break;
                    }
                }
            }
            if !applied { return; }
        }
        if sim.hash == self.pos.hash {
            self.rep_hashes = hashes;
        }
    }

    fn search_best_move(&mut self, fen: &str, uci_history: &str, diff: &str, style: &str) -> String {
        let (st_id, st_weights) = style_from_str(style);
        if self.cached_style_id != st_id {
            self.clear_search_tt();
            self.cached_style_id = st_id;
        }
        self.cur_style = st_weights;
        self.use_eval_tt = false;

        if !self.pos.load_fen(fen, &self.tables) {
            return String::new();
        }
        self.root_side = self.pos.side;

        let hist_trimmed = uci_history.trim();
        let plies_played = if hist_trimmed.is_empty() { 0 } else { hist_trimmed.split_whitespace().count() };

        // Livro de aberturas por estilo
        if diff != "beginner" && plies_played < 14 {
            if let Some(cands) = lookup_book(hist_trimmed, style) {
                let mut moves = [0u32; 256];
                let len = self.pos.generate_moves(false, &self.tables, &mut moves);
                let mut legal_book = Vec::new();
                for i in 0..len {
                    let m = moves[i];
                    if self.pos.make_move(m, 0, &self.tables) {
                        let u = move_to_uci(m);
                        if cands.iter().any(|&c| c == u) {
                            legal_book.push(m);
                        }
                        self.pos.unmake_move(m, 0);
                    }
                }
                if !legal_book.is_empty() {
                    let idx = (now_ms() as usize) % legal_book.len();
                    return move_to_uci(legal_book[idx]);
                }
            }
        }

        let mut pseudo = [0u32; 256];
        let plen = self.pos.generate_moves(false, &self.tables, &mut pseudo);
        let mut root_moves = [0u32; 256];
        let mut rlen = 0usize;
        for i in 0..plen {
            let m = pseudo[i];
            if self.pos.make_move(m, 0, &self.tables) {
                root_moves[rlen] = m;
                rlen += 1;
                self.pos.unmake_move(m, 0);
            }
        }
        if rlen == 0 { return String::new(); }
        if rlen == 1 { return move_to_uci(root_moves[0]); }

        if diff == "beginner" {
            let idx = (now_ms() as usize) % rlen;
            return move_to_uci(root_moves[idx]);
        }

        let phase_mult = if (14..=68).contains(&plies_played) {
            1.25
        } else if plies_played < 14 {
            0.85
        } else {
            1.0
        };

        let (max_depth, base_soft, base_hard, noise): (i32, f64, f64, i32) = match diff {
            "apprentice" => (2, 80.0, 120.0, 60),
            "easy" => (4, 150.0, 220.0, 20),
            "medium" => (7, 360.0, 540.0, 0),
            "hard" => (12, 800.0, 1200.0, 0),
            "grandmaster" => (16, 1350.0, 2000.0, 0),
            "maximum" => (22, 2200.0, 3200.0, 0),
            _ => (8, 450.0, 650.0, 0),
        };

        let soft_limit = base_soft * phase_mult;
        let hard_limit = base_hard * phase_mult;

        self.killers = [[0; 2]; MAX_PLY + 4];
        self.counter_moves = [[0; 64]; 13];
        for p in 1..=12 {
            for sq in 0..64 {
                self.history[p][sq] >>= 1;
            }
        }
        self.populate_rep_from_history(hist_trimmed);

        self.nodes = 0;
        self.start_ms = now_ms();
        self.time_limit_ms = hard_limit;
        self.aborted = false;

        let mut best_global = root_moves[0];
        let mut prev_score = 0i32;
        let mut stable_depths = 0i32;
        let mut rng = (now_ms() as u64) ^ 0x517C_C1B7_2722_0A95;

        for d in 1..=max_depth {
            let mut scores = [0i32; 256];
            for i in 0..rlen {
                scores[i] = self.score_move(root_moves[i], best_global, 0, 0);
            }

            let (mut alpha, mut beta) = (-INF, INF);
            if d >= 4 && noise == 0 && prev_score.abs() < MATE - 200 {
                alpha = prev_score - 55;
                beta = prev_score + 55;
            }

            let mut iter_res: Option<(u32, i32)> = None;
            for attempt in 0..2 {
                if attempt == 1 {
                    alpha = -INF;
                    beta = INF;
                }
                let mut cur_a = alpha;
                let mut loc_best_m = root_moves[0];
                let mut loc_best_s = -INF;
                let mut work_moves = root_moves;
                let mut work_scores = scores;

                for i in 0..rlen {
                    let (m, _) = Self::pick_next(&mut work_moves, &mut work_scores, rlen, i);
                    let mp = self.pos.board[m_from(m)] as usize;
                    let mto = m_to(m);
                    self.pos.make_move(m, 0, &self.tables);
                    let mut sc = if i == 0 {
                        -self.negamax(d - 1, -beta, -cur_a, 1, true, mp, mto)
                    } else {
                        let mut s = -self.negamax(d - 1, -cur_a - 1, -cur_a, 1, true, mp, mto);
                        if s > cur_a && s < beta {
                            s = -self.negamax(d - 1, -beta, -cur_a, 1, true, mp, mto);
                        }
                        s
                    };
                    self.pos.unmake_move(m, 0);

                    if self.aborted { break; }

                    if noise > 0 {
                        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
                        let n = ((rng % (noise as u64 * 2 + 1)) as i32) - noise;
                        sc += n;
                    }

                    if sc > loc_best_s {
                        loc_best_s = sc;
                        loc_best_m = m;
                        if sc > cur_a { cur_a = sc; }
                    }
                }

                if self.aborted {
                    iter_res = None;
                    break;
                }
                if attempt == 0 && (loc_best_s <= alpha || loc_best_s >= beta) {
                    continue;
                }
                iter_res = Some((loc_best_m, loc_best_s));
                break;
            }

            if let Some((bm, bs)) = iter_res {
                let changed = bm != best_global;
                let drop = prev_score - bs;
                best_global = bm;
                prev_score = bs;
                stable_depths = if changed { 0 } else { stable_depths + 1 };

                if bs > MATE - 100 { break; }

                let elapsed = now_ms() - self.start_ms;
                if noise == 0 && d >= 6 {
                    if stable_depths >= 3 && drop < 25 && elapsed >= soft_limit * 0.72 { break; }
                    let eff_soft = if changed || drop > 45 { hard_limit * 0.85 } else { soft_limit };
                    if elapsed >= eff_soft { break; }
                } else if elapsed >= soft_limit {
                    break;
                }
            } else {
                break;
            }
        }

        move_to_uci(best_global)
    }

    fn analyze_position(&mut self, fen: &str, target_depth: u8, cap_ms: f64) -> String {
        self.cur_style = STYLE_REVIEW;
        self.use_eval_tt = true;

        if !self.pos.load_fen(fen, &self.tables) {
            return "0|0|0||0|0".to_string();
        }
        self.root_side = self.pos.side;

        let mut pseudo = [0u32; 256];
        let plen = self.pos.generate_moves(false, &self.tables, &mut pseudo);
        let mut root_moves = [0u32; 256];
        let mut rlen = 0usize;
        for i in 0..plen {
            let m = pseudo[i];
            if self.pos.make_move(m, 0, &self.tables) {
                root_moves[rlen] = m;
                rlen += 1;
                self.pos.unmake_move(m, 0);
            }
        }

        if rlen == 0 {
            let in_check = self.pos.is_attacked(self.pos.king_sq(self.pos.side), self.pos.side ^ 1, &self.tables);
            let score_side = if in_check { -MATE } else { 0 };
            let score_white = if self.pos.side == 0 { score_side } else { -score_side };
            return format!("{}|{}|{}||{}|0", score_white, score_side, score_side, if in_check { 1 } else { 0 });
        }

        self.killers = [[0; 2]; MAX_PLY + 4];
        self.counter_moves = [[0; 64]; 13];
        self.rep_hashes.clear();
        self.nodes = 0;
        self.start_ms = now_ms();
        self.time_limit_ms = cap_ms;
        self.aborted = false;

        let mut best_m = root_moves[0];
        let mut best_s = self.evaluate();
        let mut second_s = best_s;
        let max_d = (target_depth as i32).max(1);

        for d in 1..=max_d {
            let mut work_moves = root_moves;
            let mut scores = [0i32; 256];
            for i in 0..rlen {
                scores[i] = self.score_move(work_moves[i], best_m, 0, 0);
            }

            let mut cur_best_m = root_moves[0];
            let mut cur_best_s = -INF;
            let mut cur_second_s = -INF;
            let mut alpha = -INF;

            for i in 0..rlen {
                let (m, _) = Self::pick_next(&mut work_moves, &mut scores, rlen, i);
                let mp = self.pos.board[m_from(m)] as usize;
                let mto = m_to(m);
                self.pos.make_move(m, 0, &self.tables);
                let sc = -self.negamax(d - 1, -INF, -alpha, 1, true, mp, mto);
                self.pos.unmake_move(m, 0);

                if self.aborted { break; }

                if sc > cur_best_s {
                    cur_second_s = cur_best_s;
                    cur_best_s = sc;
                    cur_best_m = m;
                    if d < max_d && sc > alpha { alpha = sc; }
                } else if sc > cur_second_s {
                    cur_second_s = sc;
                }
            }

            if !self.aborted {
                best_m = cur_best_m;
                best_s = cur_best_s;
                second_s = if cur_second_s == -INF { cur_best_s } else { cur_second_s };
                if best_s > MATE - 100 { break; }
            } else {
                break;
            }
            if (now_ms() - self.start_ms) >= cap_ms * 0.75 { break; }
        }

        let score_white = if self.pos.side == 0 { best_s } else { -best_s };
        let is_mate = best_s.abs() > MATE - 200;
        let mate_in = if is_mate {
            let plies = MATE - best_s.abs();
            ((plies + 1) / 2).max(1)
        } else {
            0
        };

        format!(
            "{}|{}|{}|{}|{}|{}",
            score_white,
            best_s,
            second_s,
            move_to_uci(best_m),
            if is_mate { 1 } else { 0 },
            mate_in
        )
    }
}

// Livro de Aberturas por Estilo
fn lookup_book(key: &str, style: &str) -> Option<&'static [&'static str]> {
    if style == "aggressive" {
        let s: Option<&[&str]> = match key {
            "" => Some(&["e2e4"]),
            "e2e4" => Some(&["c7c5", "e7e5"]),
            "d2d4" => Some(&["g8f6"]),
            "e2e4 e7e5" => Some(&["g1f3"]),
            "e2e4 e7e5 g1f3 b8c6" => Some(&["d2d4", "f1c4"]),
            "e2e4 e7e5 g1f3 b8c6 f1c4 g8f6" => Some(&["d2d4", "f3g5"]),
            "e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6 b1c3" => Some(&["a7a6", "g7g6"]),
            "d2d4 g8f6 c2c4" => Some(&["g7g6"]),
            _ => None,
        };
        if s.is_some() { return s; }
    } else if style == "positional" {
        let s: Option<&[&str]> = match key {
            "" => Some(&["d2d4", "c2c4", "g1f3"]),
            "e2e4" => Some(&["c7c6", "e7e6", "e7e5"]),
            "d2d4" => Some(&["d7d5", "g8f6"]),
            "e2e4 e7e5 g1f3 b8c6" => Some(&["f1b5"]),
            "e2e4 e7e5 g1f3 b8c6 f1c4 f8c5" => Some(&["c2c3", "d2d3"]),
            "e2e4 e7e5 g1f3 b8c6 f1c4 g8f6" => Some(&["d2d3"]),
            "d2d4 d7d5" => Some(&["c2c4", "c1f4"]),
            "d2d4 g8f6 c2c4" => Some(&["e7e6"]),
            _ => None,
        };
        if s.is_some() { return s; }
    }

    match key {
        "" => Some(&["e2e4", "d2d4", "g1f3", "c2c4"]),
        "e2e4" => Some(&["e7e5", "c7c5", "e7e6", "c7c6"]),
        "d2d4" => Some(&["d7d5", "g8f6"]),
        "g1f3" => Some(&["d7d5", "g8f6"]),
        "c2c4" => Some(&["e7e5", "g8f6", "c7c5"]),
        "e2e4 e7e5" => Some(&["g1f3", "b1c3"]),
        "e2e4 e7e5 g1f3" => Some(&["b8c6", "g8f6"]),
        "e2e4 e7e5 g1f3 b8c6" => Some(&["f1c4", "f1b5", "d2d4"]),
        "e2e4 e7e5 g1f3 b8c6 f1c4" => Some(&["f8c5", "g8f6"]),
        "e2e4 e7e5 g1f3 b8c6 f1c4 f8c5" => Some(&["c2c3", "d2d3", "e1g1"]),
        "e2e4 e7e5 g1f3 b8c6 f1c4 f8c5 c2c3" => Some(&["g8f6", "d7d6"]),
        "e2e4 e7e5 g1f3 b8c6 f1c4 f8c5 c2c3 g8f6" => Some(&["d2d3", "d2d4"]),
        "e2e4 e7e5 g1f3 b8c6 f1c4 g8f6" => Some(&["d2d3", "b1c3", "f3g5"]),
        "e2e4 e7e5 g1f3 b8c6 f1c4 g8f6 d2d3" => Some(&["f8c5", "f8e7"]),
        "e2e4 e7e5 g1f3 b8c6 f1c4 g8f6 f3g5" => Some(&["d7d5"]),
        "e2e4 e7e5 g1f3 b8c6 f1c4 g8f6 f3g5 d7d5" => Some(&["e4d5"]),
        "e2e4 e7e5 g1f3 b8c6 f1b5" => Some(&["a7a6", "g8f6"]),
        "e2e4 e7e5 g1f3 b8c6 f1b5 a7a6" => Some(&["b5a4"]),
        "e2e4 e7e5 g1f3 b8c6 f1b5 a7a6 b5a4" => Some(&["g8f6"]),
        "e2e4 e7e5 g1f3 b8c6 f1b5 a7a6 b5a4 g8f6" => Some(&["e1g1"]),
        "e2e4 e7e5 g1f3 b8c6 f1b5 a7a6 b5a4 g8f6 e1g1" => Some(&["f8e7", "b7b5"]),
        "e2e4 e7e5 g1f3 b8c6 d2d4" => Some(&["e5d4"]),
        "e2e4 e7e5 g1f3 b8c6 d2d4 e5d4" => Some(&["f3d4"]),
        "e2e4 e7e5 g1f3 b8c6 d2d4 e5d4 f3d4" => Some(&["g8f6", "f8c5"]),
        "e2e4 e7e5 b1c3" => Some(&["g8f6", "b8c6"]),
        "e2e4 e7e5 b1c3 g8f6" => Some(&["g1f3", "f1c4"]),
        "e2e4 e7e5 b1c3 g8f6 g1f3" => Some(&["b8c6"]),
        "e2e4 e7e5 b1c3 g8f6 g1f3 b8c6" => Some(&["f1b5", "d2d4", "f1c4"]),
        "e2e4 e7e5 g1f3 b8c6 b1c3" => Some(&["g8f6"]),
        "e2e4 e7e5 g1f3 b8c6 b1c3 g8f6" => Some(&["f1b5", "d2d4", "f1c4"]),
        "e2e4 c7c5" => Some(&["g1f3", "b1c3"]),
        "e2e4 c7c5 g1f3" => Some(&["d7d6", "b8c6", "e7e6"]),
        "e2e4 c7c5 g1f3 d7d6" => Some(&["d2d4"]),
        "e2e4 c7c5 g1f3 d7d6 d2d4" => Some(&["c5d4"]),
        "e2e4 c7c5 g1f3 d7d6 d2d4 c5d4" => Some(&["f3d4"]),
        "e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4" => Some(&["g8f6"]),
        "e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6" => Some(&["b1c3"]),
        "e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6 b1c3" => Some(&["a7a6", "b8c6", "g7g6"]),
        "e2e4 c7c5 g1f3 b8c6" => Some(&["d2d4"]),
        "e2e4 c7c5 g1f3 b8c6 d2d4" => Some(&["c5d4"]),
        "e2e4 c7c5 g1f3 b8c6 d2d4 c5d4" => Some(&["f3d4"]),
        "e2e4 e7e6" => Some(&["d2d4"]),
        "e2e4 e7e6 d2d4" => Some(&["d7d5"]),
        "e2e4 e7e6 d2d4 d7d5" => Some(&["b1c3", "e4e5", "b1d2"]),
        "e2e4 c7c6" => Some(&["d2d4"]),
        "e2e4 c7c6 d2d4" => Some(&["d7d5"]),
        "e2e4 c7c6 d2d4 d7d5" => Some(&["b1c3", "e4e5"]),
        "d2d4 d7d5" => Some(&["c2c4", "g1f3", "c1f4"]),
        "d2d4 d7d5 c2c4" => Some(&["e7e6", "c7c6"]),
        "d2d4 d7d5 c2c4 e7e6" => Some(&["b1c3", "g1f3"]),
        "d2d4 d7d5 c2c4 e7e6 b1c3" => Some(&["g8f6"]),
        "d2d4 d7d5 c2c4 e7e6 b1c3 g8f6" => Some(&["c4d5", "c1g5", "g1f3"]),
        "d2d4 d7d5 c2c4 e7e6 b1c3 g8f6 c4d5" => Some(&["e6d5"]),
        "d2d4 d7d5 c2c4 e7e6 b1c3 g8f6 c4d5 e6d5" => Some(&["c1g5", "c1f4", "g1f3"]),
        "d2d4 d7d5 c2c4 c7c6" => Some(&["g1f3", "b1c3"]),
        "d2d4 g8f6" => Some(&["c2c4", "g1f3", "c1f4"]),
        "d2d4 g8f6 c2c4" => Some(&["e7e6", "g7g6"]),
        "d2d4 g8f6 c2c4 e7e6" => Some(&["b1c3", "g1f3"]),
        "d2d4 g8f6 c2c4 g7g6" => Some(&["b1c3"]),
        "d2d4 g8f6 c2c4 g7g6 b1c3" => Some(&["f8g7", "d7d5"]),
        _ => None,
    }
}

thread_local! {
    static ENGINE: RefCell<Engine> = RefCell::new(Engine::new());
}

#[wasm_bindgen]
pub fn search_best_move(fen: &str, uci_history: &str, diff: &str, style: &str) -> String {
    ENGINE.with(|e| e.borrow_mut().search_best_move(fen, uci_history, diff, style))
}

#[wasm_bindgen]
pub fn analyze_position(fen: &str, depth: u8, cap_ms: f64) -> String {
    ENGINE.with(|e| e.borrow_mut().analyze_position(fen, depth, cap_ms))
}

#[wasm_bindgen]
pub fn is_book_move(uci_history_before: &str, move_uci: &str) -> bool {
    let key = uci_history_before.trim();
    for st in ["balanced", "aggressive", "positional"] {
        if let Some(cands) = lookup_book(key, st) {
            if cands.iter().any(|&c| c == move_uci) {
                return true;
            }
        }
    }
    false
}

#[wasm_bindgen]
pub fn clear_tt() {
    ENGINE.with(|e| e.borrow_mut().clear_all_tt());
}

#[wasm_bindgen]
pub fn clear_search_tt() {
    ENGINE.with(|e| e.borrow_mut().clear_search_tt());
}

#[wasm_bindgen]
pub fn engine_version() -> String {
    "Erratic Chess v4.0 (Rust/WASM Bitboards)".to_string()
}
