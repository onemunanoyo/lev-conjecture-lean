import Sym
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Fintype.Pi

open Finset
open scoped Classical
noncomputable section
namespace LevSwap

variable {Ω A : Type*} [Fintype Ω] [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- Uniformity transfer, in unnormalised counts, for any finite sample space. -/
theorem invert (f : Ω → A) (z : A) (E : ℝ) (hE : 0 ≤ E)
    (hf : ∀ ψ : AddChar A ℂ, ψ ≠ 0 → ‖∑ ω, ψ (f ω)‖ ≤ E) :
    |((univ.filter fun ω => f ω = z).card : ℝ) * Fintype.card A - Fintype.card Ω|
      ≤ Fintype.card A * E := by
  let T (ψ : AddChar A ℂ) := ∑ ω, ψ (f ω - z)
  have hT : ∑ ψ, T ψ =
      ((univ.filter fun ω => f ω = z).card : ℂ) * Fintype.card A := by
    unfold T
    rw [sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h0 : T 0 = (Fintype.card Ω : ℂ) := by simp [T]
  have he := sum_erase_eq_sub (f := T) (mem_univ (0 : AddChar A ℂ))
  rw [hT, h0] at he
  have hb : ∀ ψ ∈ univ.erase (0 : AddChar A ℂ), ‖T ψ‖ ≤ E := by
    intro ψ hψ
    unfold T
    simp_rw [sub_eq_add_neg, AddChar.map_add_eq_mul, ← sum_mul,
      norm_mul, AddChar.norm_apply, mul_one]
    exact hf ψ (mem_erase.mp hψ).1
  have hc : (univ.erase (0 : AddChar A ℂ)).card ≤ Fintype.card A := by
    simp
  have hn : |((univ.filter fun ω => f ω = z).card : ℝ) * Fintype.card A - Fintype.card Ω| =
      ‖∑ ψ ∈ univ.erase (0 : AddChar A ℂ), T ψ‖ := by
    rw [he, ← Real.norm_eq_abs, ← Complex.norm_real]
    simp
  rw [hn]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (sum_le_sum hb) ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hE

omit [Fintype A] [DecidableEq A] in
lemma map_sum_char {D : Type*} (s : Finset D) (ψ : AddChar A ℂ) (g : D → A) :
    ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]


variable {I K G : Type*} [Fintype I] [Fintype K] [Fintype G] [DecidableEq I]
  [DecidableEq K] [DecidableEq G] [AddCommGroup G]

def coord (j : K) : G →+ (K → G) where
  toFun x i := if i = j then x else 0
  map_zero' := by ext i; simp
  map_add' x y := by ext i; by_cases h : i = j <;> simp [h]

def site (B : K → Finset I) (t : I) : G →+ (K → G) where
  toFun x i := if t ∈ B i then x else 0
  map_zero' := by ext i; simp
  map_add' x y := by ext i; by_cases h : t ∈ B i <;> simp [h]

omit [Fintype G] [DecidableEq G] in
theorem nonzero_coord (ψ : AddChar (K → G) ℂ) (hψ : ψ ≠ 0) :
    ∃ j : K, ψ.compAddMonoidHom (coord j) ≠ 0 := by
  by_contra! h
  apply hψ
  ext x
  have hx : x = ∑ j : K, coord j (x j) := by
    ext i
    simp [Finset.sum_apply, coord]
  calc
    ψ x = ψ (∑ j : K, coord j (x j)) := congrArg ψ hx
    _ = 1 := by
      rw [map_sum_char]
      apply prod_eq_one
      intro i _
      change ψ.compAddMonoidHom (coord i) (x i) = 1
      rw [h i, AddChar.zero_apply]

theorem long_count (m : ℕ) (hm : 16 * m ≤ Fintype.card G)
    (R : Finset I) (B : K → Finset I) (target : K → G)
    (hR : m ≤ R.card) (hB : ∀ i, m ≤ (B i).card)
    (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (hr : ∀ i, Disjoint R (B i)) :
    |((univ.filter fun π : I ≃ G => ∀ i, ∑ t ∈ B i, π t = target i).card : ℝ)
      * (Fintype.card G : ℝ) ^ Fintype.card K - Fintype.card (I ≃ G)| ≤
      (Fintype.card G : ℝ) ^ Fintype.card K *
      ((6 / 7 : ℝ) ^ m * Fintype.card (I ≃ G)) := by
  let f (π : I ≃ G) := ∑ t : I, site B t (π t)
  have heq : ∀ π : I ≃ G, f π = target ↔ ∀ i, ∑ t ∈ B i, π t = target i := by
    intro π
    rw [funext_iff]
    simp [f, Finset.sum_apply, site]
  have hc : (Fintype.card G : ℝ) ^ Fintype.card K = Fintype.card (K → G) := by
    rw [Fintype.card_fun, Nat.cast_pow]
  rw [hc, show (univ.filter fun π : I ≃ G => ∀ i, ∑ t ∈ B i, π t = target i) =
      (univ.filter fun π : I ≃ G => f π = target) by ext; simp [heq]]
  apply invert f target _ (by positivity)
  intro ψ hψ
  obtain ⟨j,hj⟩ := nonzero_coord ψ hψ
  let θ (t : I) := ψ.compAddMonoidHom (site B t)
  have h1 : m ≤ (univ.filter fun t : I => θ t = ψ.compAddMonoidHom (coord j)).card := by
    refine (hB j).trans (card_le_card ?_)
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _, congrArg (fun p => ψ.compAddMonoidHom p) ?_⟩
    ext x i
    by_cases h : i = j
    · subst i; simp [site, coord, ht]
    · have hn : t ∉ B i := fun hti => disjoint_left.mp (hd h) hti ht
      simp [site, coord, h, hn]
  have h0 : m ≤ (univ.filter fun t : I => θ t = 0).card := by
    refine hR.trans (card_le_card ?_)
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hsite : ∀ x : G, site B t x = 0 := by
      intro x
      ext i
      have hn : t ∉ B i := fun hti => disjoint_left.mp (hr i) ht hti
      simp [site, hn]
    ext x
    simp [θ, hsite]
  simp only [f, map_sum_char]
  exact block m hm θ _ hj h1 h0

/-- Every specified vector of block sums has absolute probability error
at most (6/7)^m under the uniform law on bijections. -/
theorem long_probability [Nonempty (I ≃ G)] (m : ℕ) (hm : 16 * m ≤ Fintype.card G)
    (R : Finset I) (B : K → Finset I) (target : K → G)
    (hR : m ≤ R.card) (hB : ∀ i, m ≤ (B i).card)
    (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (hr : ∀ i, Disjoint R (B i)) :
    |((univ.filter fun π : I ≃ G => ∀ i, ∑ t ∈ B i, π t = target i).card : ℝ)
      / Fintype.card (I ≃ G) - 1 / (Fintype.card G : ℝ) ^ Fintype.card K| ≤
      (6 / 7 : ℝ) ^ m := by
  have h := long_count m hm R B target hR hB hd hr
  have hp : 0 < (Fintype.card (I ≃ G) : ℝ) := by positivity
  have hq : 0 < (Fintype.card G : ℝ) ^ Fintype.card K := by positivity
  rw [div_sub_div _ _ hp.ne' hq.ne', mul_one, abs_div, abs_of_pos (mul_pos hp hq),
      div_le_iff₀ (mul_pos hp hq)]
  exact h.trans_eq (by ring)

#print axioms invert
#print axioms long_count
#print axioms long_probability
end LevSwap
