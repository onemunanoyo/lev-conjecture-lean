import Relative
import LongCollision
import BadSets
import Squeeze
import Reduction
import Uniform

open Filter Finset
open scoped Topology

namespace LevSpec
universe u
section Finite
variable (G : Type u) [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem good_relative {k m : ℕ} (hm : 16*m ≤ Fintype.card G)
    (s : Finset (Fin (Fintype.card G))) (hs : s.card = k+1)
    (hgood : s ∉ LevBad.fullBad (Fintype.card G) k m) :
    |LevLimit.relative (prefixSum G) (k+1) s| ≤
      (Fintype.card G : ℝ)^k * (6/7 : ℝ)^m := by
  obtain ⟨f, hf, himg, h0, hg⟩ := LevBad.full_good hgood hs
  have he : f = s.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique hs (fun j => by rw [← himg]; exact mem_image_of_mem _ (mem_univ j)) hf
  rw [relative_sorted G s hs, ← he, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (LevAtoms.long_collision G m hm f hf h0 hg) (by positivity)

theorem actual_moment_error (k m : ℕ) (hm : 16*m ≤ Fintype.card G) :
    |LevLimit.uniformMoment (prefixSum G) (k+1) -
        ((Fintype.card G).choose (k+1) : ℝ)/(Fintype.card G : ℝ)^(k+1)| ≤
      (Fintype.card G : ℝ)^k * (6/7 : ℝ)^m +
      ((k+1 : ℝ) * (((k+1 : ℕ)^k : ℝ)+1)) * (m : ℝ)/(Fintype.card G : ℝ) := by
  let n := Fintype.card G
  let C : ℝ := ((k+1 : ℕ)^k : ℝ)+1
  let D := LevBad.fullBad n k m
  have hB := LevLimit.good_bad_bound (prefixSum G) (Fintype.card_fin _) (Nat.succ_pos k)
    D (δ := (n : ℝ)^k * (6/7 : ℝ)^m) (C := C)
    (by positivity) (by dsimp [C]; positivity)
    (fun s hs hgood => good_relative G hm s hs hgood)
    (fun s hs _ => rough_relative G s hs)
  have hD : (D.card : ℝ) ≤ (k+1 : ℝ) * (m : ℝ) * (n : ℝ)^k := by
    exact_mod_cast LevBad.fullBad_card n k m
  have hn : (n : ℝ) ≠ 0 := by dsimp [n]; positivity
  have hDC : 0 ≤ C := by dsimp [C]; positivity
  apply hB.trans
  apply add_le_add_right
  calc
    (D.card : ℝ) / (n : ℝ)^(k+1) * C ≤
        ((k+1 : ℝ) * m * (n : ℝ)^k) / (n : ℝ)^(k+1) * C :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD (by positivity)) hDC
    _ = ((k+1 : ℝ)*C) * m / n := by
      field_simp [hn]
      ring
end Finite

theorem actual_full_prefix_moments : FullPrefixMomentClaim.{u} := by
  intro A _ _ hcard k
  classical
  let n := fun i => Fintype.card (A i)
  have hsame (i : ℕ) (j : ℕ) :
      fullPrefixMoment (A i) j = LevLimit.uniformMoment (prefixSum (A i)) j := by
    unfold fullPrefixMoment
    congr 1
    exact Subsingleton.elim _ _
  cases k with
  | zero =>
    have hs (i : ℕ) : fullPrefixMoment (A i) 0 = 1 := by
      rw [hsame]
      letI : Nonempty (Ordering (A i)) := ⟨(Fintype.equivFin (A i)).symm⟩
      exact LevLimit.moment_zero _
    simpa only [hs, Nat.factorial_zero, Nat.cast_one, div_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  | succ k =>
    apply LevSqueeze.moment_from_error_bound n hcard (k+1) k _
      ((k+1 : ℝ) * (((k+1 : ℕ)^k : ℝ)+1))
    filter_upwards [hcard.eventually LevCutoff.sqrt_budget] with i hi
    rw [hsame]
    exact actual_moment_error (A i) k (Nat.sqrt (n i)) hi

/-- Lev's original expected distinct-prefix proportion for sequences of
unbounded finite abelian groups. -/
theorem lev : Conjecture.{u} :=
  conjecture_of_actual_full_prefix_moments actual_full_prefix_moments

/-- Same theorem in the directly uniform epsilon form. -/
theorem lev_uniform : UniformConjecture.{u} := uniform_of_conjecture lev

#print axioms actual_full_prefix_moments
#print axioms lev
#print axioms lev_uniform
end LevSpec
