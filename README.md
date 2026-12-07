# Verified Talos CRT-ElGamal Encrypted IoT Stream Queries in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-talos/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-talos/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Talos: Encrypted Query Processing for the Internet of Things* by Hossein Shafagh, Anwar Hithnawi, Andreas Dröscher, Simon Duquennoy, and Wen Hu (13th ACM Conference on Embedded Networked Sensor Systems — SenSys 2015, pp. 197–210), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Talos** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Additive EC-ElGamal Homomorphic IoT Tally (`AdditiveECElGamalTally.lean`)**: Proves `(∑ (m_t + sk * r_t)) - sk * (∑ r_t) = ∑ m_t` across arbitrary IoT time-series windows while using `256`-bit ECC ciphertexts (`64 B` vs `512 B` Paillier — **`8×` smaller** for 802.15.4 sensor packets!).
- **CRT-Partitioned Baby-Step Giant-Step Speedup (`CRTPartitionedDLogSpeedup.lean`)**: Proves why solving `k` small discrete logs of `b / k` bits (`k · 2^{b / (2k)}`) beats monolithic BSGS (`2^{b / 2}`): for `32`-bit sums split into two `16`-bit CRT moduli, `2 * 2^8 = 512 < 65,536 = 2^{16}` (**`128×` speedup**; for `64`-bit split into four `16`-bit CRT moduli, `4 * 256 = 1,024` vs `2^{32} = 4.29 × 10^9`, a **`4,194,304×` speedup**!!).
- **Overflow-Free Window Bound (`StreamBatchOverflowGuard.lean`)**: Proves `∑_{t < T} m_t < M_crt` whenever `m_t ≤ V_max` and `T * V_max < M_crt`.
- **CRT-Modulus Overflow Silent Wrap Counterexample (`TalosSoundnessExtractor.lean`)**: Proves that because cloud homomorphic addition adds each CRT ciphertext independently (`mod q_curve`, NOT carrying across `d_j`!), any sensor sum `S ≥ ∏ d_j` wraps `S mod (∏ d_j)`, and even worse: individual CRT share sums `(∑ (m_t mod d_j))` do NOT equal `(∑ m_t) mod d_j` unless reduced mod `d_j` after discrete-log recovery (`(m1 % d + m2 % d) % d = (m1 + m2) % d` requires `T * (d - 1) < BSGS_bound`!!).

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Talos's lifted additive EC-ElGamal homomorphic sensor stream sum `∑_{t=1}^T (r_t G, m_t G + r_t PK)` decrypting to `(∑ m_t) · G` | `ec_elgamal_homomorphic_window_decryption_exponent`, `ec_ciphertext_fits_single_802_15_4_frame_vs_paillier`, `rerandomization_preserves_decrypted_sum`, `cloud_ciphertext_hides_individual_sensor_reading`, `bandwidth_saving_8x_over_paillier`, `window_ciphertexts_are_component_sums` | [`AdditiveECElGamalTally.lean`](VerifiedTalos/AdditiveECElGamalTally.lean) |
| Talos's CRT exponent partitioning (`m mod d_1, m mod d_2` with `d_1 ≈ d_2 ≈ 2^{16}`) cutting baby-step giant-step discrete-log decryption of a `32`-bit aggregate from `2^{16} = 65,536` down to `2 · 2^8 = 512` EC ops (`128×` faster on mobile!) | `two_partition_32bit_bsgs_128x_faster`, `four_partition_64bit_bsgs_4million_x_faster`, `bsgs_decomposition_covers_entire_exponent_range`, `post_dlog_mod_recovers_exact_sum_residue`, `precomputed_baby_table_reused_across_all_partitions` | [`CRTPartitionedDLogSpeedup.lean`](VerifiedTalos/CRTPartitionedDLogSpeedup.lean) |
| Sensor batch window limit `T · maxSensorReading < d_1 · d_2` ensuring homomorphic integer sum `∑_{t=1}^T m_t` never wraps the CRT dynamic range `M = ∏ d_j` | `window_sum_strictly_within_crt_modulus`, `per_channel_unreduced_exponent_bounded_by_T_times_d_minus_1`, `concrete_1000_readings_13bit_crt_fits_23bit_bsgs`, `sub_window_tree_split_reduces_max_exponent`, `two_coprime_17bit_moduli_cover_32bit_iot_sum` | [`StreamBatchOverflowGuard.lean`](VerifiedTalos/StreamBatchOverflowGuard.lean) |
| CRT partition dynamic-range overflow counterexample (`∑ m_t ≥ d_1 · d_2` silently wraps modulo `d_1 · d_2` instead of `q_curve`, returning a completely wrong IoT sum!) | `undersized_bsgs_bound_d_fails_on_just_two_homomorphic_additions`, `exceeding_crt_product_modulus_silently_wraps_sensor_sum`, `non_coprime_crt_moduli_collide_inside_product`, `properly_sized_bsgs_and_crt_decodes_exact_sum` | [`TalosSoundnessExtractor.lean`](VerifiedTalos/TalosSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Accumulated Unreduced CRT Share Sum Growth `T · (d_j - 1)` Exceeding `d_j` Before Final `mod d_j`! ([`TalosSoundnessExtractor.lean`](VerifiedTalos/TalosSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: A subtle trap in CRT-ElGamal: each sensor encrypts `s_{t,j} := m_t mod d_j ∈ [0, d_j)`. When the cloud homomorphically adds `T` ciphertexts on the elliptic curve (whose group order is `q ≈ 2^{256} ≫ d_j`), the decrypted exponent in channel `j` is the **integer sum** `∑_{t=1}^T (m_t mod d_j) ≤ T · (d_j - 1)`, which **exceeds `d_j`** as soon as `T ≥ 2`!!
   - **Our Solution**: We machine-check BOTH that a BSGS table sized only to `[0, d_j)` FAILS on `T = 2` (`(d_j - 1) + (d_j - 1) = 2 d_j - 2 ≥ d_j` — out-of-range DLog failure!!), AND that sizing BSGS to `[0, T · (d_j - 1)]` followed by post-DLog `(dlog_j mod d_j)` recovers exact `(∑_{t=1}^T m_t) mod d_j`!
2. **`64 B` EC-ElGamal vs. `512 B` 2048-Bit Paillier on 127-Byte IEEE 802.15.4 Frames ([`AdditiveECElGamalTally.lean`](VerifiedTalos/AdditiveECElGamalTally.lean))**:
   - **Open Problem During Verification**: 2048-bit Paillier requires `512` bytes (`5+` fragmented 6LoWPAN frames per sensor reading).
   - **Our Solution**: We prove single-frame `64 < 102` payload fit vs `512 > 102` fragmentation.

## Scope

This repository mechanizes Talos's additive EC-ElGamal sensor tallies, CRT-partitioned BSGS discrete-log speedup (`4.19M×` at 64-bit), `T · (d_j - 1)` unreduced-exponent BSGS sizing, and CRT dynamic-range wrap counterexamples.

## Axiom Audit

[`VerifiedTalos/Audit/Axioms.lean`](VerifiedTalos/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedTalos/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_talos,
  author       = {Xu, Hao},
  title        = {{Verified Talos}: A {Lean~4} Formalization of CRT-Partitioned Small-Exponent Additive EC-ElGamal IoT Aggregation, Baby-Step Giant-Step Sublinear Discrete-Log Recovery, Per-Partition Overflow Guard Bounds, and Partition-Wrap CRT Corruption Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-talos}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Talos: Encrypted Query Processing for the Internet of Things* by Hossein Shafagh, Anwar Hithnawi, Andreas Dröscher, Simon Duquennoy, and Wen Hu (13th ACM Conference on Embedded Networked Sensor Systems — SenSys 2015, pp. 197–210). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
