module
public import BHPT.PathCPanelRows

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair DLaw ConditionalBanks


/-- x and y prescribe a single available label, z prescribes both.
There is no replacement of a paired mask by independent occurrences. -/
def labels (L : SideLayout b) (i : Fin b) : Role → List V
  | .x => [FStock.named L false i]
  | .y => [FStock.named L true i]
  | .z => [FStock.named L false i,FStock.named L true i]

def physicalWord (L : SideLayout b) (W : List (Site b)) :=
  W.flatMap fun a => labels L a.2 a.1

theorem labels_spec (L : SideLayout b) (i : Fin b) (a : Role) :
    (labels L i a).Nodup ∧ (labels L i a).length ≤ 2 ∧
    ∀ x∈labels L i a, ∃ s, FStock.named L s i = x := by
  have neq : FStock.named L false i ≠ FStock.named L true i :=
    fun e => Bool.false_ne_true (unique L e).1
  cases a
  all_goals simp [labels,neq]

theorem word_spec (L : SideLayout b) (W : List (Site b))
    (nd : (W.map Prod.snd).Nodup) :
    (physicalWord L W).Nodup ∧ (physicalWord L W).length ≤ 2*W.length ∧
    ∀ x∈physicalWord L W, x≠L.special := by
  induction W with
  | nil => simp [physicalWord]
  | cons a W ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨wn,wl,wa⟩ := ih nd.2
    obtain ⟨an,al,ah⟩ := labels_spec L a.2 a.1
    change (labels L a.2 a.1 ++ physicalWord L W).Nodup ∧ _
    refine ⟨List.nodup_append.mpr ⟨an,wn,?_⟩,?_,?_⟩
    · intro x hx y hy e
      subst y
      obtain ⟨s,rfl⟩ := ah x hx
      obtain ⟨a',mem,in'⟩ := List.mem_flatMap.mp hy
      obtain ⟨t,e⟩ := (labels_spec L a'.2 a'.1).2.2 _ in'
      exact nd.1 (List.mem_map.mpr ⟨a',mem,(unique L e).2⟩)
    · change (labels L a.2 a.1 ++ physicalWord L W).length ≤ _
      rw [List.length_append,List.length_cons]
      omega
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · obtain ⟨s,rfl⟩ := ah x h
        exact live L _ _
      · exact wa _ h

theorem labels_all (i : Fin j) (a : Site b) :
    (labels L a.2 a.1).all (D.before i) = Arm.both D i a.2 a.1 := by
  rcases a with ⟨a,x⟩
  cases a <;> simp [Arm.both,labels,bit]

theorem labels_rate (L : SideLayout b) (a : Site b) (F : Rat) :
    F^(labels L a.2 a.1).length = incoming F a.1 := by
  rcases a with ⟨a,x⟩
  cases a <;> simp only [labels,List.length_cons,List.length_nil,
    Rat.pow_succ,Rat.pow_zero,Rat.one_mul,incoming]

theorem word_all (i : Fin j) (W : List (Site b)) :
    (physicalWord L W).all (D.before i) = W.all (fun a => Arm.both D i a.2 a.1) := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    change (labels L a.2 a.1 ++ physicalWord L W).all (D.before i) = _
    rw [List.all_append,labels_all,ih,List.all_cons]

theorem word_rate (L : SideLayout b) (W : List (Site b)) (F : Rat) :
    F^(physicalWord L W).length = (W.map (fun a => incoming F a.1)).prod := by
  induction W with
  | nil => simp [physicalWord,Rat.pow_zero]
  | cons a W ih =>
    change F^(labels L a.2 a.1 ++ physicalWord L W).length = _
    rw [List.length_append,product,labels_rate,ih,List.map_cons,List.prod_cons]

end BHPT.PathCase.StageG.CPanel
