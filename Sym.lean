import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact swap exposure and contraction for a uniformly random bijection. -/
open Finset
open scoped Classical
noncomputable section
namespace LevSwap
variable {I J G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

def exchange (x y : I) : (I ≃ G) ≃ (I ≃ G) where
  toFun π := (Equiv.swap x y).trans π
  invFun π := (Equiv.swap x y).trans π
  left_inv π := by ext i; simp [Equiv.swap_apply_self]
  right_inv π := by ext i; simp [Equiv.swap_apply_self]

omit [Fintype I] [Fintype G] [DecidableEq G] in
@[simp] lemma exchange_apply (x y : I) (π : I ≃ G) (i : I) :
    exchange x y π i = π (Equiv.swap x y i) := rfl

def sym (F : G → G → ℂ) (x y : G) : ℂ := (F x y + F y x) / 2

theorem expose (x y : I) (F : G → G → ℂ) (R : (I ≃ G) → ℂ)
    (h : ∀ π, R (exchange x y π) = R π) :
    (∑ π : I ≃ G, R π * F (π x) (π y)) =
      ∑ π : I ≃ G, R π * sym F (π x) (π y) := by
  have e := (exchange (G := G) x y).sum_comp (fun π => R π * F (π x) (π y))
  simp only [h, exchange_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at e
  simp only [sym, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib, e]
  ring

variable (a b : J → I) (ha : Function.Injective a) (hb : Function.Injective b)
  (hab : ∀ i j, a i ≠ b j)
include ha hb hab

theorem symmetrize (s : Finset J) (F : G → G → ℂ) (R : (I ≃ G) → ℂ)
    (hR : ∀ i ∈ s, ∀ π, R (exchange (a i) (b i) π) = R π) :
    (∑ π : I ≃ G, R π * ∏ i ∈ s, F (π (a i)) (π (b i))) =
      ∑ π : I ≃ G, R π * ∏ i ∈ s, sym F (π (a i)) (π (b i)) := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi, ← mul_assoc]
    have hne : ∀ j ∈ s, i ≠ j := fun j hj hij => hi (hij.symm ▸ hj)
    have key : ∀ j ∈ s, ∀ π : I ≃ G,
        R (exchange (a j) (b j) π) *
          F (exchange (a j) (b j) π (a i)) (exchange (a j) (b j) π (b i)) =
        R π * F (π (a i)) (π (b i)) := by
      intro j hj π
      rw [hR j (mem_insert_of_mem hj), exchange_apply, exchange_apply,
          Equiv.swap_apply_of_ne_of_ne (ha.ne (hne j hj)) (hab i j),
          Equiv.swap_apply_of_ne_of_ne (hab j i).symm (hb.ne (hne j hj))]
    rw [ih (fun π => R π * F (π (a i)) (π (b i))) key]
    have hinv : ∀ π : I ≃ G,
        R (exchange (a i) (b i) π) * (∏ j ∈ s, sym F
          (exchange (a i) (b i) π (a j)) (exchange (a i) (b i) π (b j))) =
        R π * ∏ j ∈ s, sym F (π (a j)) (π (b j)) := by
      intro π
      rw [hR i (mem_insert_self ..)]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [exchange_apply, exchange_apply,
          Equiv.swap_apply_of_ne_of_ne (ha.ne (hne j hj).symm) (hab j i),
          Equiv.swap_apply_of_ne_of_ne (hab i j).symm (hb.ne (hne j hj).symm)]
    simpa only [mul_right_comm] using expose (a i) (b i) F
      (fun π => R π * ∏ j ∈ s, sym F (π (a j)) (π (b j))) hinv


omit ha hb hab in
theorem average_site (x : I) (u : Finset I) (hu : 7 * Fintype.card G ≤ 8 * u.card)
    (hn : 0 < u.card) (R : (I ≃ G) → ℝ) (hR : ∀ π, 0 ≤ R π)
    (W : (I ≃ G) → G → ℝ) (hW : ∀ π y, 0 ≤ W π y)
    (hbound : ∀ π, (∑ y : G, W π y) ≤ 3 / 4 * Fintype.card G)
    (hinv : ∀ z ∈ u, ∀ π : I ≃ G,
       R (exchange x z π) = R π ∧ W (exchange x z π) = W π) :
    (∑ π : I ≃ G, R π * W π (π x)) ≤ (6 / 7) * ∑ π : I ≃ G, R π := by
  have ht : (0 : ℝ) < u.card := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ ht
  have he : ∀ z ∈ u, (∑ π : I ≃ G, R π * W π (π x)) =
      ∑ π : I ≃ G, R π * W π (π z) := by
    intro z hz
    rw [← (exchange (G := G) x z).sum_comp (fun π => R π * W π (π x))]
    refine sum_congr rfl fun π _ => ?_
    rw [(hinv z hz π).1, (hinv z hz π).2, exchange_apply, Equiv.swap_apply_left]
  rw [← nsmul_eq_mul, ← sum_const, sum_congr (show u = u from rfl) he, sum_comm,
      ← mul_assoc, mul_sum]
  apply sum_le_sum
  intro π _
  rw [← mul_sum, mul_comm _ (R π)]
  apply mul_le_mul_of_nonneg_left _ (hR π)
  have hu' : 7 * (Fintype.card G : ℝ) ≤ 8 * u.card := by exact_mod_cast hu
  calc
    _ ≤ ∑ z : I, W π (π z) := sum_le_sum_of_subset_of_nonneg
          (subset_univ _) (fun z _ _ => hW π (π z))
    _ = ∑ y : G, W π y := π.sum_comp (W π)
    _ ≤ _ := by linarith [hbound π]

omit ha in
theorem contraction (s : Finset J) (hn : 16 * s.card ≤ Fintype.card G)
    (W : G → G → ℝ) (hW : ∀ x y, 0 ≤ W x y)
    (hbound : ∀ x, (∑ y : G, W x y) ≤ 3 / 4 * Fintype.card G) :
    (∑ π : I ≃ G, ∏ i ∈ s, W (π (a i)) (π (b i))) ≤
      (6 / 7 : ℝ) ^ s.card * Fintype.card (I ≃ G) := by
  classical
  by_cases h : Nonempty (I ≃ G)
  · obtain ⟨e⟩ := h
    have hcard := Fintype.card_congr e
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi] at hn ⊢
      let d := insert (a i) (s.image a ∪ s.image b)
      let u := (univ : Finset I) \ d
      have hd : d.card ≤ 2 * s.card + 1 := by
        have h₁ := card_insert_le (a i) (s.image a ∪ s.image b)
        have h₂ := card_union_le (s.image a) (s.image b)
        have h₃ : (s.image a).card ≤ s.card := card_image_le
        have h₄ : (s.image b).card ≤ s.card := card_image_le
        unfold d
        omega
      have hu : u.card = Fintype.card I - d.card := by
        simp [u, card_sdiff_of_subset]
      let R := fun π : I ≃ G => ∏ j ∈ s, W (π (a j)) (π (b j))
      have step := average_site (b i) u (by omega) (by omega) R
        (fun π => prod_nonneg fun _ _ => hW _ _) (fun π => W (π (a i)))
        (fun π y => hW _ _) (fun π => hbound _) (by
          intro z hz π
          have hz' := (mem_sdiff.mp hz).2
          constructor
          · apply prod_congr rfl
            intro j hj
            have hji : j ≠ i := fun he => hi (he ▸ hj)
            have ha' : a j ≠ z := by
              rintro rfl
              exact hz' (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem a hj)))
            have hb' : b j ≠ z := by
              rintro rfl
              exact hz' (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem b hj)))
            rw [exchange_apply, exchange_apply, Equiv.swap_apply_of_ne_of_ne (hab j i) ha',
                Equiv.swap_apply_of_ne_of_ne (hb.ne hji) hb']
          · have haz : a i ≠ z := by
              rintro rfl
              exact hz' (mem_insert_self ..)
            simp only [exchange_apply, Equiv.swap_apply_of_ne_of_ne (hab i i) haz])
      simp only [prod_insert hi, pow_succ', mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num : (0 : ℝ) ≤ 6/7))
      simpa only [R, mul_comm] using step
  · letI : IsEmpty (I ≃ G) := not_nonempty_iff.mp h
    simp

open scoped ComplexConjugate

omit ha hb hab in
omit [DecidableEq G] in
theorem unit_bound (f : G → ℂ) (hf : ∀ x, ‖f x‖ = 1)
    (hz : ∑ y, f y = 0) (x : G) :
    (∑ y, ‖sym (fun u _ => f u) x y‖) ≤ 3 / 4 * Fintype.card G := by
  calc
    _ ≤ ∑ y : G, (3 + (f y * conj (f x)).re) / 4 := by
      apply sum_le_sum
      intro y _
      simp only [sym, norm_div, Complex.norm_ofNat, add_comm (f x)]
      have he := Complex.normSq_add (f y) (f x)
      simp only [Complex.normSq_eq_norm_sq, hf] at he
      nlinarith [sq_nonneg (‖f y + f x‖ - 2)]
    _ = _ := by
      rw [← sum_div, sum_add_distrib, ← Complex.re_sum, ← sum_mul, hz]
      simp
      ring

theorem fourier [AddCommGroup G] (s : Finset J) (hn : 16 * s.card ≤ Fintype.card G)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) (R : (I ≃ G) → ℂ)
    (hR : ∀ i ∈ s, ∀ π, R (exchange (a i) (b i) π) = R π)
    (hu : ∀ π, ‖R π‖ = 1) :
    ‖∑ π : I ≃ G, R π * ∏ i ∈ s, χ (π (a i))‖ ≤
      (6 / 7 : ℝ) ^ s.card * Fintype.card (I ≃ G) := by
  rw [symmetrize a b ha hb hab s (fun x _ => χ x) R hR]
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul, hu, one_mul, norm_prod]
  exact contraction a b hb hab s hn (fun x y => ‖sym (fun u _ => χ u) x y‖)
    (fun _ _ => norm_nonneg _) (unit_bound χ χ.norm_apply
      (AddChar.sum_eq_zero_iff_ne_zero.mpr hχ))

omit ha hb hab in
theorem block [AddCommGroup G] (m : ℕ) (hm : 16 * m ≤ Fintype.card G)
    (θ : I → AddChar G ℂ) (χ : AddChar G ℂ) (hχ : χ ≠ 0)
    (h₁ : m ≤ (univ.filter fun t => θ t = χ).card)
    (h₀ : m ≤ (univ.filter fun t => θ t = 0).card) :
    ‖∑ π : I ≃ G, ∏ t : I, θ t (π t)‖ ≤
      (6 / 7 : ℝ) ^ m * Fintype.card (I ≃ G) := by
  classical
  let A := univ.filter fun t => θ t = χ
  let B := univ.filter fun t => θ t = 0
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin m) ≤ Fintype.card A by rw [Fintype.card_fin, Fintype.card_coe]; exact h₁)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin m) ≤ Fintype.card B by rw [Fintype.card_fin, Fintype.card_coe]; exact h₀)
  let u : Fin m → I := fun i => (e i).val
  let v : Fin m → I := fun i => (f i).val
  have he : Function.Injective u := Subtype.val_injective.comp e.injective
  have hf : Function.Injective v := Subtype.val_injective.comp f.injective
  have hu : ∀ i, θ (u i) = χ := fun i => (mem_filter.mp (e i).property).2
  have hv : ∀ i, θ (v i) = 0 := fun i => (mem_filter.mp (f i).property).2
  have hd : ∀ i j, u i ≠ v j := by
    intro i j hij
    exact hχ ((hu i).symm.trans ((congrArg θ hij).trans (hv j)))
  let U := univ.image u
  let R (π : I ≃ G) := ∏ t ∈ univ \ U, θ t (π t)
  have heq : ∀ π : I ≃ G, (∏ t : I, θ t (π t)) = R π * ∏ i : Fin m, χ (π (u i)) := by
    intro π
    rw [← prod_sdiff (subset_univ U), show U = univ.image u from rfl,
        prod_image he.injOn]
    simp only [hu, R, U]
  have hinv : ∀ i ∈ univ, ∀ π, R (exchange (u i) (v i) π) = R π := by
    intro i _ π
    apply prod_congr rfl
    intro t ht
    have ht' : t ≠ u i := by
      rintro rfl
      exact (mem_sdiff.mp ht).2 (mem_image_of_mem u (mem_univ _))
    by_cases ht'' : t = v i
    · simp [ht'', hv]
    · rw [exchange_apply, Equiv.swap_apply_of_ne_of_ne ht' ht'']
  have hr : ∀ π, ‖R π‖ = 1 := by intro π; simp [R, norm_prod]
  simp_rw [heq]
  simpa only [card_univ, Fintype.card_fin] using fourier u v he hf hd univ
    (by simpa using hm) χ hχ R hinv hr

#print axioms LevSwap.block
end LevSwap
