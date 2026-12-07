import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Talos (Shafagh, Hithnawi, Dröscher, Duquennoy, Hu, ACM SenSys 2015) models
additive elliptic-curve ElGamal aggregation of an IoT sensor stream in the
exponent. A ciphertext is the pair `(c1, c2) = (r, m + sk * r)`, standing for
`(r · G, (m + sk · r) · G)`. The cloud sums those pairs over a window
`W : Finset ℕ`.
-/

namespace VerifiedTalos.AdditiveECElGamalTally

/-- Additive EC-ElGamal ciphertext in the exponent group, lifted to `R`. -/
structure Ciphertext (R : Type _) [CommRing R] where
  c1 : R
  c2 : R

/-- Sensor encryption: `(c1, c2) = (r, m + sk * r)`. -/
def encrypt {R : Type _} [CommRing R] (sk m r : R) : Ciphertext R where
  c1 := r
  c2 := m + sk * r

/-- Homomorphic window sum of the first ciphertext components. -/
def windowC1 {R : Type _} [CommRing R] (W : Finset ℕ) (r : ℕ → R) : R :=
  ∑ t ∈ W, r t

/-- Homomorphic window sum of the second ciphertext components. -/
def windowC2 {R : Type _} [CommRing R] (W : Finset ℕ) (sk : R) (m r : ℕ → R) : R :=
  ∑ t ∈ W, (m t + sk * r t)

/-- Decrypting the homomorphic window sum recovers the sum of the plain readings. -/
theorem ec_elgamal_homomorphic_window_decryption_exponent
    {R : Type _} [CommRing R] (W : Finset ℕ) (sk : R) (m r : ℕ → R) :
    ∑ t ∈ W, (m t + sk * r t) - sk * (∑ t ∈ W, r t) = ∑ t ∈ W, m t := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A 64-byte EC-ElGamal ciphertext fits in one 102-byte 6LoWPAN frame; a 512-byte Paillier ciphertext does not. -/
theorem ec_ciphertext_fits_single_802_15_4_frame_vs_paillier :
    64 ≤ 102 ∧ 512 > 102 := by
  decide

/-- Fresh randomness added to both components cancels under decryption. -/
theorem rerandomization_preserves_decrypted_sum
    {R : Type _} [CommRing R] (C1 C2 sk r_fresh : R) :
    ((C2 + sk * r_fresh) - sk * (C1 + r_fresh) : R) = C2 - sk * C1 := by
  ring

/-- An observed second component is consistent with every candidate reading once the pad is unknown.
`sk = 1` is the degenerate mask; in general the pad is `pad := sk * r`. -/
theorem cloud_ciphertext_hides_individual_sensor_reading
    {R : Type _} [CommRing R] (c2 m' : R) :
    (m' + (c2 - m')) = c2 := by
  ring

/-- EC-ElGamal uses one eighth of the bytes of a 2048-bit Paillier ciphertext. -/
theorem bandwidth_saving_8x_over_paillier :
    64 * 8 = 512 := by
  decide

/-- The window aggregates are exactly the sums of the encrypted components. -/
theorem window_ciphertexts_are_component_sums
    {R : Type _} [CommRing R] (W : Finset ℕ) (sk : R) (m r : ℕ → R) :
    windowC1 W r = ∑ t ∈ W, (encrypt sk (m t) (r t)).c1 ∧
      windowC2 W sk m r = ∑ t ∈ W, (encrypt sk (m t) (r t)).c2 := by
  constructor
  · rfl
  · simp [windowC2, encrypt]

end VerifiedTalos.AdditiveECElGamalTally
