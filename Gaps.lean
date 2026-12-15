import Largest
import Spec
import Mathlib.Algebra.BigOperators.Fin

namespace LevAtoms
open Finset
variable {n k : ℕ}

def gap (f : Fin (k+1) → Fin n) (i : Fin k) : Finset (Fin n) :=
  univ.filter fun x => f i.castSucc < x ∧ x ≤ f i.succ

def rest (f : Fin (k+1) → Fin n) : Finset (Fin n) :=
  (univ.biUnion (gap f))ᶜ

theorem gap_mem (f : Fin (k+1) → Fin n) (i : Fin k) (x : Fin n) :
    x ∈ gap f i ↔ f i.castSucc < x ∧ x ≤ f i.succ := by simp [gap]

theorem gap_nonempty (f : Fin (k+1) → Fin n) (hf : StrictMono f) (i : Fin k) :
    (gap f i).Nonempty :=
  ⟨f i.succ,(gap_mem _ _ _).mpr ⟨hf Fin.castSucc_lt_succ, le_rfl⟩⟩

theorem gap_card (f : Fin (k+1) → Fin n) (i : Fin k) :
    (gap f i).card = (f i.succ).val - (f i.castSucc).val := by
  have h : gap f i = Ioc (f i.castSucc) (f i.succ) := by ext; simp [gap_mem]
  rw [h, Fin.card_Ioc]

theorem gap_disjoint (f : Fin (k+1) → Fin n) (hf : StrictMono f) :
    Pairwise fun i j => Disjoint (gap f i) (gap f j) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hi,hi'⟩ := (gap_mem _ _ _).mp hx
  obtain ⟨hj,hj'⟩ := (gap_mem _ _ _).mp hy
  rcases lt_or_gt_of_ne hij with h|h
  · exact hj.not_ge (hi'.trans (hf.monotone (show i.succ ≤ j.castSucc from h)))
  · exact hi.not_ge (hj'.trans (hf.monotone (show j.succ ≤ i.castSucc from h)))

theorem rest_disjoint (f : Fin (k+1) → Fin n) (i : Fin k) :
    Disjoint (rest f) (gap f i) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact (mem_compl.mp hx) <| mem_biUnion.mpr ⟨i,mem_univ _,hy⟩

theorem rest_card (f : Fin (k+1) → Fin n) (hf : StrictMono f) :
    (f 0).val + 1 ≤ (rest f).card := by
  rw [← Fin.card_Iic]
  apply card_le_card
  intro x hx
  apply mem_compl.mpr
  intro h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact ((gap_mem _ _ _).mp hi).1.not_ge ((mem_Iic.mp hx).trans (hf.monotone (Fin.zero_le _)))

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem sum_gap (f : Fin (k+1) → Fin (Fintype.card G)) (hf : StrictMono f)
    (a : LevSpec.Ordering G) (i : Fin k) :
    ∑ x ∈ gap f i, a x =
      LevSpec.prefixSum G a (f i.succ) - LevSpec.prefixSum G a (f i.castSucc) := by
  unfold LevSpec.prefixSum
  rw [List.sum_take_ofFn, List.sum_take_ofFn, eq_sub_iff_add_eq]
  have h : (f i.castSucc).val < (f i.succ).val := hf Fin.castSucc_lt_succ
  have hd : Disjoint (gap f i)
      (univ.filter fun x : Fin (Fintype.card G) => x.val < (f i.castSucc).val + 1) := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact ((gap_mem _ _ _).mp hx).1.not_ge (Nat.le_of_lt_succ (mem_filter.mp hx').2)
  rw [← sum_union hd]
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_union, gap_mem, mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def]
  omega

theorem collision_iff (f : Fin (k+1) → Fin (Fintype.card G)) (hf : StrictMono f)
    (a : LevSpec.Ordering G) :
    (∃ y, ∀ i, LevSpec.prefixSum G a (f i) = y) ↔
      (∀ i, ∑ x ∈ gap f i, a x = 0) := by
  constructor
  · rintro ⟨y,h⟩ i
    rw [sum_gap _ hf, h, h, sub_self]
  · intro h
    refine ⟨LevSpec.prefixSum G a (f 0), ?_⟩
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hh := h i
      rw [sum_gap _ hf, sub_eq_zero] at hh
      exact hh.trans ih

theorem sum_rest (f : Fin (k+1) → Fin (Fintype.card G)) (hf : StrictMono f)
    (a : LevSpec.Ordering G) (h : ∀ i, ∑ x ∈ gap f i, a x = 0) :
    ∑ x ∈ rest f, a x = ∑ x : G, x := by
  have hu : ∑ x ∈ univ.biUnion (gap f), a x = 0 := by
    rw [sum_biUnion (fun i _ j _ hij => gap_disjoint f hf hij)]
    simp [h]
  have hc := sum_add_sum_compl (univ.biUnion (gap f)) (fun x => a x)
  rw [hu,zero_add] at hc
  exact hc.trans (Equiv.sum_comp a id)

#print axioms gap_card
#print axioms rest_card
#print axioms sum_gap
#print axioms collision_iff
#print axioms sum_rest
end LevAtoms
