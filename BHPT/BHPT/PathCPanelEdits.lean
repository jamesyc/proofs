module
public import BHPT.PathCPanelDraw

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks
variable {b : Nat}
local notation "V" => Fin (hostOrder b)

theorem both {α : Type} (W : List α) (f g u v : α→Bool) :
    edits W (fun x => f x && u x) (fun x => g x && v x)
      ≤ edits W f g + edits W u v := by
  have pair (s t : α→Bool) : condition [s,t] = (fun x => s x && t x) := by
    funext x; simp [condition]
  simpa only [List.map_cons,List.map_nil,pair,List.sum_cons,List.sum_nil,Nat.add_zero]
    using edits_condition W [(f,g),(u,v)]

theorem restriction {n : Nat} (a : Edge.Embedding n (hostOrder b))
    (p q : V→Bool) :
    edits (List.finRange n) (p ∘ a.toFun) (q ∘ a.toFun) ≤
      edits (List.finRange (hostOrder b)) p q := by
  have nd : ((List.finRange n).map a.toFun).Nodup :=
    List.Pairwise.map _ (fun _ _ neq e => neq (a.injective e)) (List.nodup_finRange n)
  let g := fun x => p x != q x
  change (List.finRange n).countP (g ∘ a.toFun) ≤ (List.finRange (hostOrder b)).countP g
  rw [←List.countP_map,List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist nd)
  intro x hx
  exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hx).2⟩

theorem flip (G : Graph (hostOrder b)) (x : V) : (fun y => AdjBit G y x) = AdjBit G x := by
  funext y
  exact Bool.eq_iff_iff.mpr (by
    rw [adjBit_true,adjBit_true]
    exact ⟨G.adj_symm,G.adj_symm⟩)

/-- Per-root damage is stated on the original physical hosts, not
the random paired indices. -/
def Damage (o : V) (H G : Graph (hostOrder b)) (r : Nat) :=
  ∀ x, x≠o → edits (List.finRange (hostOrder b)) (AdjBit H x) (AdjBit G x) ≤ r

theorem damage_of_deletion {o : V} {H : Graph (hostOrder b)}
    {R : List (Edge (hostOrder b))} {r : Nat}
    (cap : ∀ x, x≠o → edgeIncidence x R ≤ r) : Damage o H (GraphRemainder H R) r :=
  fun x hx => Nat.le_trans (degree_edits H R x _ (List.nodup_finRange _)) (cap x hx)

theorem roots {o : V} {H G : Graph (hostOrder b)} {r : Nat}
    (ed : Damage o H G r) {X : List V} (active : ∀ x∈X, x≠o) :
    edits (List.finRange (hostOrder b)) (fun v => X.all (fun x => AdjBit H v x))
      (fun v => X.all (fun x => AdjBit G v x)) ≤ X.length*r := by
  induction X with
  | nil => simp [edits]
  | cons x X ih =>
    simp only [List.all_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    have step := both (List.finRange (hostOrder b)) (fun v => AdjBit H v x)
      (fun v => AdjBit G v x) (fun v => X.all (fun w => AdjBit H v w))
      (fun v => X.all (fun w => AdjBit G v w))
    refine Nat.le_trans step ?_
    rw [flip H x,flip G x,Nat.add_comm (X.length*r)]
    exact Nat.add_le_add (ed x (active x (List.mem_cons_self ..)))
      (ih (fun y hy => active y (List.mem_cons_of_mem x hy)))

theorem projection {o : V} {H G : Graph (hostOrder b)} {f g : V→Bool} {r s : Nat}
    (ed : Damage o H G r) (adj : edits (List.finRange (hostOrder b)) f g ≤ s)
    {X : List V} (active : ∀ x∈X, x≠o)
    (a : Edge.Embedding b (hostOrder b)) :
    edits (List.finRange b) (poolLabel H f X ∘ a.toFun)
      (poolLabel G g X ∘ a.toFun) ≤ s+X.length*r := by
  apply Nat.le_trans (restriction a _ _)
  apply Nat.le_trans (both _ f g (fun v => X.all (fun x => AdjBit H v x))
    (fun v => X.all (fun x => AdjBit G v x)))
  exact Nat.add_le_add adj (roots ed active)

theorem cost {α : Type} (W : List α) (f g : α→Bool) {r : Nat}
    (h : edits W f g ≤ r) :
    Near (W.countP g:Rat) (W.countP f:Rat) (r:Rat) := by
  have u := countP_compare W g f
  rw [edits_comm] at u
  have d := countP_compare W f g
  constructor <;> rw [←Rat.natCast_add] <;> exact Rat.natCast_le_natCast.mpr (by omega)

end BHPT.PathCase.StageG.CPanel
