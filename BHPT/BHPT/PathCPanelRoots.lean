module
public import BHPT.PathCPanelCells

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks
variable {b : Nat}
local notation "V" => Fin (hostOrder b)

/-- The side of the *variable* slot and side of the *fixed* label
are different pieces of data for cross literals. -/
def banks : Role → Role → Bool × Bool
  | .x,.y => (false,true)
  | .y,.x => (true,false)
  | .x,.z => (false,false)
  | .z,.x => (false,false)
  | .y,.z => (true,true)
  | .z,.y => (true,true)
  | _,_ => (true,false)

def base (L : SideLayout b) (c : Role) (a : Site b) :=
  FStock.named L (banks c a.1).2 a.2

def band (L : SideLayout b) (c : Role) (s : Bool) (A : List (Site b)) :=
  (A.filter fun a => (banks c a.1).1 == s).map (base L c)

theorem paid_aim (L : SideLayout b) (G : Graph (hostOrder b))
    (c : Role) (a : Site b) (i : Fin b) :
    Arm.aimBit L G c a i =
      AdjBit G (FStock.named L (banks c a.1).1 i) (base L c a) := by
  rw [←show (fun v => AdjBit G v (FStock.named L (banks c a.1).1 i))
      (base L c a) = AdjBit G (FStock.named L (banks c a.1).1 i) (base L c a)
    from congrFun (flip G _) _]
  rcases a with ⟨a,x⟩
  cases c <;> cases a <;> rfl

theorem live (L : SideLayout b) (s : Bool) (i : Fin b) :
    FStock.named L s i ≠ L.special := by
  cases s
  · exact L.left_active i
  · exact L.right_active i

theorem unique (L : SideLayout b) {s t : Bool} {i j : Fin b}
    (e : FStock.named L s i = FStock.named L t j) : s=t ∧ i=j := by
  have h (u : Bool) (k : Fin b) : FStock.named L u k = DPair.Projection.site L u k := by
    cases u <;> rfl
  rw [h,h] at e
  exact DPair.Projection.site_unique _ e

theorem simple (L : SideLayout b) (c : Role) (s : Bool) {A : List (Site b)}
    (nd : (A.map Prod.snd).Nodup) : (band L c s A).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_filter.mpr
  exact (List.pairwise_map.mp nd).imp (fun h _ _ e => h (unique L e).2)

theorem away (L : SideLayout b) (c : Role) (s : Bool) (A : List (Site b)) :
    ∀ x∈band L c s A, x ≠ L.special := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact live L _ _

theorem total (L : SideLayout b) (c : Role) (A : List (Site b)) :
    (band L c false A).length + (band L c true A).length = A.length := by
  simp only [band,List.length_map]
  induction A with
  | nil => rfl
  | cons a A ih =>
    cases h : (banks c a.1).1 <;> simp [h] at ih ⊢ <;> omega

noncomputable def gates (L : SideLayout b) (G : Graph (hostOrder b))
    (X Y : List V) (i : Fin b) : Bool :=
  Arm.sites L G false X i && Arm.sites L G true Y i

theorem observe (L : SideLayout b) (G : Graph (hostOrder b)) (c : Role)
    (A : List (Site b)) :
    Arm.lane L G c A = gates L G (band L c false A) (band L c true A) := by
  funext i
  simp only [Arm.lane,condition,List.all_map,gates,Arm.sites,band,List.all_filter]
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.all_cons,Function.comp_apply,paid_aim] at ih ⊢
    rw [ih]
    cases h : (banks c a.1).1 <;> simp [Bool.and_assoc,Bool.and_left_comm]

end BHPT.PathCase.StageG.CPanel
