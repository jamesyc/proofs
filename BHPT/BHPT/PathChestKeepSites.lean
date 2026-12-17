module
public import BHPT.PathChestDebitedSites

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}

def carries (D : DBook A L G j q) (P : PaidOrdinaryAtoms D.roster.templates)
    (M : Fin j → List (Fin (hostOrder b))) :=
  ∀ i x, D.afterFree P i x = false → x∈M i

def afterWalls (D : DBook A L G j q) (P : PaidOrdinaryAtoms D.roster.templates)
    (i : Fin j) := (List.finRange (hostOrder b)).filter (fun x => !(D.afterFree P i x))

theorem afterWalls_carry (D : DBook A L G j q) (P : PaidOrdinaryAtoms D.roster.templates) :
    carries D P (afterWalls D P) := by
  intro i x f
  exact List.mem_filter.mpr ⟨List.mem_finRange _,by simp [f]⟩



variable {I : Earlier A G} {V : LongRows J A}

variable {a c : CropAddress C} {x : Fin (hostOrder b)} {e : Edge (hostOrder b)}

theorem carries.before (h : carries D P M) {i} (blocked : D.before i x = false) :
    x∈M i := by
  apply h i x
  simp [DBook.afterFree,DBook.free,SideLayout.DIndexReceipt.remaining,blocked]

theorem planned_old {u : KeyE b j n} (s : carries D P M)
    (key : planned D V a u) {y : Fin (Fam a.1).order}
    (ext : ¬(C a.1).cutInterior y) : blockedE J M u (A.image a.1 y) := by
  cases u with
  | inl p =>
    obtain ⟨z,rfl,_⟩ := key
    exact s.before (D.blocked _ _ ext)
  | inr i =>
    change a = V.addr i at key
    have eq : a.1 = V.owner (J.guest i) := (congrArg Sigma.fst key).trans (V.guest i)
    change J.free (J.guest i) (A.image a.1 y) = false
    revert y
    rw [eq]
    intro x
    exact V.closed (J.guest i) x

theorem planned_new {u : KeyE b j n}
    (s : Bindings I D E V) (mask : carries D P M)
    (same : a.1=c.1) (key : planned D V a u)
    (h : debitedSite I P R c x) : blockedE J M u x := by
  cases u with
  | inl p =>
    obtain ⟨z,rfl,_⟩ := key
    rcases h with ⟨hc,r⟩ | ⟨i,k,rfl,r⟩ | ⟨i,rfl,r⟩
    · exact mask.before (s.closedD _ hc p.1 x same.symm r)
    · obtain e := D.guestInj (show D.guest p.1=D.guest i from same)
      subst i
      exact mask _ _ (double_later r)
    · exact False.elim (s.shortSeven _ _ same)
  | inr i =>
    change a = V.addr i at key
    have eq : c.1 = V.owner (J.guest i) :=
      same.symm.trans ((congrArg Sigma.fst key).trans (V.guest i))
    rcases h with ⟨hc,r⟩ | ⟨l,k,rfl,r⟩ | ⟨l,rfl,r⟩
    · exact s.closedF _ hc _ x eq r
    · exact False.elim (s.shortLong _ _ eq)
    · exact False.elim (s.longSeven _ _ eq.symm)

end BHPT.PathCase.StageG
