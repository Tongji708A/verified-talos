import Mathlib.Data.Int.Basic

/-!
Talos (Shafagh et al., ACM SenSys 2015) recovers a sensor sum by baby-step
giant-step on each CRT channel, then Chinese Remainder reconstruction.

Two concrete failures show why the search bound and the product modulus matter.
Homomorphic addition of residues leaves an unreduced exponent that can exceed
one modulus, so a table sized only to `d` misses the point. Reconstruction is
unique only inside `∏ d_j`, and only when the moduli are pairwise coprime.
-/

namespace VerifiedTalos.TalosSoundnessExtractor

/-- Two residues modulo `17` sum to `29`, outside a BSGS table of length `17`. -/
theorem undersized_bsgs_bound_d_fails_on_just_two_homomorphic_additions :
    (15 % 17) + (14 % 17) = 29 ∧
      29 ≥ 17 ∧
      29 % 17 = (15 + 14) % 17 := by
  decide

/-- Residues of `45` modulo `5` and `7` match `10`, so CRT in `[0, 35)` drops `35`. -/
theorem exceeding_crt_product_modulus_silently_wraps_sensor_sum :
    (20 + 25 = 45) ∧
      45 % 5 = 0 ∧
      45 % 7 = 3 ∧
      10 % 5 = 0 ∧
      10 % 7 = 3 ∧
      10 < 35 ∧
      10 ≠ 45 := by
  decide

/-- Sharing the factor `2` makes `1` and `13` agree modulo `4` and modulo `6`. -/
theorem non_coprime_crt_moduli_collide_inside_product :
    (4 * 6 = 24) ∧
      1 ≠ 13 ∧
      1 < 24 ∧
      13 < 24 ∧
      1 % 4 = 13 % 4 ∧
      1 % 6 = 13 % 6 := by
  decide

/-- A sum below `35` stays inside both per-channel BSGS bounds `2 * (d - 1)`. -/
theorem properly_sized_bsgs_and_crt_decodes_exact_sum :
    (12 + 15 = 27) ∧
      ((12 % 5) + (15 % 5)) ≤ 2 * 4 ∧
      ((12 % 7) + (15 % 7)) ≤ 2 * 6 ∧
      27 < 35 := by
  decide

end VerifiedTalos.TalosSoundnessExtractor
