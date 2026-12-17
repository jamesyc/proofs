module
public import BHPT.SmallCoreStableCopies

@[expose] public section

/-! Galvin's exact list-coloring argument from an actual ordinary
bipartite edge ranking. The output protects parallel physical copies. -/
namespace BHPT.SmallCore.StableCopies

variable {α X Y β : Type} [DecidableEq α] [DecidableEq β]

structure ListCopyColor (A : List α) (left : α→X) (right : α→Y) (allowed : α→List β) where
  shade : {x : α // x∈A}→β
  permitted : ∀ x, shade x∈allowed x.val
  left_proper : ∀ {x y}, left x.val=left y.val → shade x=shade y → x=y
  right_proper : ∀ {x y}, right x.val=right y.val → shade x=shade y → x=y

def ranked (left : α→X) (right : α→Y) (rank : α→Fin Δ) : Sides α X Y :=
  ⟨left,right,fun a => (rank a).val⟩

/-- Outgoing copy ranks are distinct and avoid the current copy rank.
There is no extra factor of two, even when two copies are parallel. -/
theorem ranked_out_less (A : List α) (an : A.Nodup) (left : α→X) (right : α→Y)
    (rank : α→Fin Δ)
    (properL : ∀ a∈A, ∀ b∈A, left a=left b → rank a=rank b → a=b)
    (properR : ∀ a∈A, ∀ b∈A, right a=right b → rank a=rank b → a=b)
    (x : α) :
    (KernelColor.out (Arc (ranked left right rank)) A x).length<Δ := by
  let S := KernelColor.out (Arc (ranked left right rank)) A x
  have sn : S.Nodup := KernelColor.out_nodup _ an x
  have sameRank {a b : α} (ha : a∈S) (hb : b∈S) (eq : rank a=rank b) : a=b := by
    have ⟨aA,aEdge⟩ := KernelColor.mem_out.mp ha
    have ⟨bA,bEdge⟩ := KernelColor.mem_out.mp hb
    change (left x=left a ∧ (rank x).val<(rank a).val) ∨
      (right x=right a ∧ (rank a).val<(rank x).val) at aEdge
    change (left x=left b ∧ (rank x).val<(rank b).val) ∨
      (right x=right b ∧ (rank b).val<(rank x).val) at bEdge
    have val := congrArg (fun i : Fin Δ => i.val) eq
    rcases aEdge with ⟨la,lt⟩ | ⟨ra,lt⟩ <;>
      rcases bEdge with ⟨lb,gt⟩ | ⟨rb,gt⟩
    · exact properL a aA b bA (la.symm.trans lb) eq
    · omega
    · omega
    · exact properR a aA b bA (ra.symm.trans rb) eq
  have distinct : (S.map rank).Nodup :=
    List.pairwise_map.mpr (sn.imp_of_mem (fun ha hb ne eq => ne (sameRank ha hb eq)))
  have subset : S.map rank⊆(List.finRange Δ).erase (rank x) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    have e := (KernelColor.mem_out.mp ha).2
    have diff : rank a≠rank x := by
      intro eq
      have val := congrArg (fun i : Fin Δ => i.val) eq
      change (left x=left a ∧ (rank x).val<(rank a).val) ∨
        (right x=right a ∧ (rank a).val<(rank x).val) at e
      rcases e with e | e <;> omega
    exact (List.mem_erase_of_ne diff).mpr (List.mem_finRange _)
  have size := distinct.length_le_of_subset subset
  simp only [List.length_map,List.length_erase_of_mem (List.mem_finRange (rank x)),
    List.length_finRange] at size
  have nonzero := (rank x).isLt
  change S.length<Δ
  omega

/-- An ordinary proper Δ-ranking is enough to handle arbitrary lists
of at least Δ distinct labels at each actual copy. -/
theorem ranked_list_color (A : List α) (an : A.Nodup) (left : α→X) (right : α→Y)
    (rank : α→Fin Δ)
    (properL : ∀ a∈A, ∀ b∈A, left a=left b → rank a=rank b → a=b)
    (properR : ∀ a∈A, ∀ b∈A, right a=right b → rank a=rank b → a=b)
    (allowed : α→List β) (nd : ∀ x∈A,(allowed x).Nodup)
    (size : ∀ x∈A,Δ≤(allowed x).length) :
    Nonempty (ListCopyColor A left right allowed) := by
  let S := ranked left right rank
  have perfect : KernelColor.Perfect (Arc S) A := by
    intro U inside distinct
    exact kernel_of_rank S U distinct
      (fun a ha b hb e eq => properL a (inside ha) b (inside hb) e (Fin.ext eq))
      (fun a ha b hb e eq => properR a (inside ha) b (inside hb) e (Fin.ext eq))
  obtain ⟨C⟩ := KernelColor.color (Arc S) A allowed an nd perfect
    (fun x hx => Nat.lt_of_lt_of_le (ranked_out_less A an left right rank properL properR x) (size x hx))
  let shade (x : {x : α // x∈A}) := Classical.choose (C.legal x.val x.property)
  have spec (x : {x : α // x∈A}) : shade x∈allowed x.val ∧ C.shade x.val=some (shade x) :=
    Classical.choose_spec (C.legal x.val x.property)
  have physicalDiff {x y : {x : α // x∈A}} (eq : shade x=shade y) :
      C.shade x.val=C.shade y.val := by rw [(spec x).2,(spec y).2,eq]
  refine ⟨⟨shade,fun x => (spec x).1,?_,?_⟩⟩
  · intro x y same eq
    by_cases tied : rank x.val=rank y.val
    · exact Subtype.ext (properL _ x.property _ y.property same tied)
    · exfalso
      have ne : (rank x.val).val≠(rank y.val).val := fun h => tied (Fin.ext h)
      by_cases lt : (rank x.val).val<(rank y.val).val
      · exact C.proper _ x.property _ y.property (.inl ⟨same,lt⟩) (physicalDiff eq)
      · exact C.proper _ y.property _ x.property (.inl ⟨same.symm,by change (rank y.val).val<(rank x.val).val; omega⟩) (physicalDiff eq).symm
  · intro x y same eq
    by_cases tied : rank x.val=rank y.val
    · exact Subtype.ext (properR _ x.property _ y.property same tied)
    · exfalso
      have ne : (rank x.val).val≠(rank y.val).val := fun h => tied (Fin.ext h)
      by_cases lt : (rank x.val).val<(rank y.val).val
      · exact C.proper _ y.property _ x.property (.inr ⟨same.symm,lt⟩) (physicalDiff eq).symm
      · exact C.proper _ x.property _ y.property (.inr ⟨same,by change (rank y.val).val<(rank x.val).val; omega⟩) (physicalDiff eq)

end BHPT.SmallCore.StableCopies
