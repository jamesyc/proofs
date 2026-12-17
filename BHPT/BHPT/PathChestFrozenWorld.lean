module
public import BHPT.PathChestFinish
public import BHPT.PathCaseGPreserve
public import BHPT.PathCaseFExit

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

/-! A pre-routing state is a literal graph G, a paired layout L,
the list S of J0 requests, and the forbidden full-host labels M.
Nothing in this world is sampled after J1 paths are routed. -/

def rowSize (S : List (Fin j × Fin b)) (r : Nat) :=
  ∀ i, S.countP (fun a => a.1 == i) = r

theorem row_mass (q : rowSize S r) : S.length = j*r := by
  have e (j : Nat) : (Series fun _ : Fin j => r) = j*r := by
    induction j with
    | zero => rw [series_zero,Nat.zero_mul]
    | succ j ih => rw [series_succ,ih,Nat.succ_mul,Nat.add_comm]
  rw [←series_count_fibres Prod.fst S,←e j]
  exact congrArg Series (funext q)

theorem guest_program_bound (J : FProgram (hostOrder b) g n) (hb : 1 ≤ b) :
    n ≤ 3*g*b := by
  let f (x : Fin n) := (J.guest x,(J.ends x).1)
  have nd : ((List.finRange n).map f).Nodup := by
    apply nodup_key (List.nodup_finRange n)
    intro a _ d _ h
    by_cases p : a = d
    · exact p
    have hh : (J.ends a).1 ∉ [(J.ends d).1,(J.ends d).2] :=
      J.old_injective a d p (congrArg Prod.fst h) _ (by simp)
    exact False.elim (hh (List.mem_cons.mpr (.inl (congrArg Prod.snd h))))
  have size := nd.length_le_of_subset (l₂:=grid (List.finRange g) (List.finRange (hostOrder b)))
    (fun _ _ => grid_mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩)
  rw [List.length_map, List.length_finRange,grid_size,List.length_finRange,List.length_finRange] at size
  calc
    n ≤ g*hostOrder b := size
    _ ≤ g*(3*b) := Nat.mul_le_mul_left _ (by unfold hostOrder;omega)
    _ = 3*g*b := by ac_rfl

def sideStock (L : SideLayout b) (G : Graph (hostOrder b)) (s : Bool) :=
  (SideLayout.induced G (FStock.embed L s)).edges.length

def crossStock (L : SideLayout b) (G : Graph (hostOrder b)) := (L.crossing G).length

structure Surplus (b j r g : Nat) (m : Bool → Nat) (x : Nat) : Prop where
  base : ∀ s, j*r ≤ m s
  upper : ∀ s, m s ≤ j*r + 33*g*b
  first : j*r ≤ x
  last : x ≤ j*r + 33*g*b


end BHPT.PathCase.StageG
