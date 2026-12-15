import BadCount

namespace LevBad
open Finset
open scoped Classical
noncomputable section
variable {n z k m : ℕ}

def short (m : ℕ) (f : Fin (k+1) → Fin n) : Prop :=
    (f 0).val + 1 < m ∨
    ∃ i : Fin k, (f i.castSucc).val ≤ (f i.succ).val ∧
      (f i.succ).val - (f i.castSucc).val < m

theorem short_card (n k m : ℕ) :
    Fintype.card {f : Fin (k+1) → Fin n // short m f} ≤ (k+1) * m * n^k := by
  let D := Fin (k+1) → Fin n
  let L : Finset D := univ.filter fun f => (f 0).val + 1 < m
  let I (i : Fin k) : Finset D := univ.filter fun f =>
    (f i.castSucc).val ≤ (f i.succ).val ∧ (f i.succ).val - (f i.castSucc).val < m
  have hL : L.card ≤ m * n^k := by
    unfold L
    rw [← Fintype.card_subtype]
    apply card_parameter 0 _ (fun f => ⟨(f.1 0).val+1, f.2⟩)
    intro f g h _
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
  have hI (i : Fin k) : (I i).card ≤ m * n^k := by
    unfold I
    rw [← Fintype.card_subtype]
    exact shortGapCard i.succ i.castSucc (ne_of_lt Fin.castSucc_lt_succ)
  have h : (univ.filter fun f : D => short m f) = L ∪ (univ.biUnion I) := by
    ext f
    simp [L,I,short]
  rw [Fintype.card_subtype, h]
  refine (card_union_le _ _).trans (le_trans (Nat.add_le_add
    hL
    (card_biUnion_le.trans (sum_le_sum fun i _ => hI i))) ?_)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

def sorted (hz : z ≤ n) (S : Finset (Fin z)) (h : S.card = k+1) : Fin (k+1) → Fin n :=
  fun i => Fin.castLE hz (S.orderEmbOfFin h i)

theorem sorted_strict (hz : z ≤ n) (S : Finset (Fin z)) (h : S.card = k+1) :
    StrictMono (sorted hz S h) := by
  intro i j hij
  exact (S.orderEmbOfFin h).strictMono hij

def badSets (hz : z ≤ n) (k m : ℕ) : Finset (Finset (Fin z)) :=
  (powersetCard (k+1) univ).filter fun S => ∃ h : S.card = k+1, short m (sorted hz S h)

theorem badSets_card (hz : z ≤ n) (k m : ℕ) :
    (badSets hz k m).card ≤ (k+1) * m * n^k := by
  have size (S : ↥(badSets hz k m)) : S.val.card = k+1 :=
    (mem_powersetCard.mp (mem_filter.mp S.property).1).2
  let enc : ↥(badSets hz k m) → {f : Fin (k+1) → Fin n // short m f} :=
    fun S => ⟨sorted hz S.val (size S), by
      obtain ⟨_,h⟩ := (mem_filter.mp S.property).2
      exact h⟩
  have hinj : Function.Injective enc := by
    intro S T h
    have he : (S.val.orderEmbOfFin (size S) : Fin (k+1) → Fin z) =
        (T.val.orderEmbOfFin (size T) : Fin (k+1) → Fin z) := by
      funext i
      exact Fin.ext (congrArg (@Fin.val n) (congrFun (congrArg Subtype.val h) i))
    apply Subtype.ext
    exact (image_orderEmbOfFin_univ S.val (size S)).symm.trans
      ((congrArg (fun g : Fin (k+1) → Fin z => univ.image g) he).trans
      (image_orderEmbOfFin_univ T.val (size T)))
  simpa using (Fintype.card_le_of_injective enc hinj).trans (short_card n k m)

theorem not_short (hz : z ≤ n) {S : Finset (Fin z)} (h : S.card = k+1)
    (good : S ∉ badSets hz k m) : ¬ short m (sorted hz S h) := by
  intro hs
  exact good (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,h⟩,h,hs⟩)

def fullBad (n k m : ℕ) : Finset (Finset (Fin n)) := badSets (le_refl n) k m

theorem fullBad_card (n k m : ℕ) :
    (fullBad n k m).card ≤ (k+1) * m * n^k :=
  badSets_card (le_refl n) k m

theorem full_good {S : Finset (Fin n)} (good : S ∉ fullBad n k m) (h : S.card = k+1) :
    ∃ f : Fin (k+1) → Fin n, StrictMono f ∧ univ.image f = S ∧
      m ≤ (f 0).val + 1 ∧ (∀ i : Fin k, m ≤ (f i.succ).val - (f i.castSucc).val) := by
  let f := sorted (le_refl n) S h
  have hs : StrictMono f := sorted_strict _ _ _
  have hn : ¬ short m f := not_short (le_refl n) h good
  refine ⟨f,hs,image_orderEmbOfFin_univ S h,le_of_not_gt (fun hl => hn (Or.inl hl)),?_⟩
  intro i
  exact le_of_not_gt fun hl => hn (Or.inr ⟨i, (hs Fin.castSucc_lt_succ).le, hl⟩)

#print axioms fullBad_card
#print axioms full_good
#print axioms short_card
#print axioms badSets_card
#print axioms not_short
end
end LevBad
