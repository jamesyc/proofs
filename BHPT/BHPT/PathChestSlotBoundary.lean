module
public import BHPT.PathChestSlotCap

@[expose] public section

/-! A cropped guest cannot present the same host endpoint twice.
Thus the guest half of the boundary condition costs exactly one.
Only real repeated unordered pairs across guests need a separate cap. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary BHPT.TerminalMoments
variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

def atEnd (a : Fin t) (x : Fin (hostOrder b)) :=
  x==E.start a || x==E.stop a

def namedAt (K : CropAddress C) (x : Fin (hostOrder b)) :=
  x=I.image K.1 (((C K.1).request K.2).site 0) ∨
  x=I.image K.1 (((C K.1).request K.2).site (Fin.last ((C K.1).kind K.2).length))

private theorem named_unique {A B : CropAddress C} {x : Fin (hostOrder b)}
    (guest : A.1=B.1) (f : namedAt (I:=I) A x) (g : namedAt (I:=I) B x) : A=B := by
  obtain ⟨s,i⟩ := A
  obtain ⟨t,j⟩ := B
  change s=t at guest
  subst t
  by_cases e : i=j
  · subst j; rfl
  have a := (C s).keeps_endpoints i
  have c := (C s).keeps_endpoints j
  apply False.elim
  rcases f with u | u <;> rcases g with v | v
  · exact (C s).request_disjoint e _ _ (I.injective _ _ _ a.1 c.1 (u.symm.trans v))
  · exact (C s).request_disjoint e _ _ (I.injective _ _ _ a.1 c.2 (u.symm.trans v))
  · exact (C s).request_disjoint e _ _ (I.injective _ _ _ a.2 c.1 (u.symm.trans v))
  · exact (C s).request_disjoint e _ _ (I.injective _ _ _ a.2 c.2 (u.symm.trans v))

theorem endpoint_unique {i j : Fin t} {x : Fin (hostOrder b)}
    (guest : (E.origin i).1=(E.origin j).1) (f : atEnd E i x=true) (g : atEnd E j x=true) : i=j := by
  simp only [atEnd,Bool.or_eq_true,beq_iff_eq] at f g
  exact E.unique (named_unique (I:=I) (x:=x) guest f g)

theorem guest_end_count (s : Fin m) (x : Fin (hostOrder b)) :
    ((jobsAt E s).filter fun i => atEnd E i x).length ≤ 1 := by
  apply singleton_count_by_unique _ ((List.nodup_finRange _).filter _)
  intro i j hi hj f g
  exact endpoint_unique E ((beq_iff_eq.mp (List.mem_filter.mp hi).2).trans
    (beq_iff_eq.mp (List.mem_filter.mp hj).2).symm) f g

theorem ends_are_fixed (a : Fin t) :
    backupFixed (S:=E.roster.templates) a=[E.start a,E.stop a] := by
  change ((List.finRange 2).map (fun s : Fin 2 =>
    if s.val=0 then E.start a else E.stop a)) = _
  rw [show List.finRange 2 = [(0:Fin 2),1] by decide]
  rfl

theorem fixed_end_mask (x : Fin (hostOrder b)) (a : Fin t) :
    atomDeficitMask E.roster.templates (.inr x) a = atEnd E a x := by
  change decide (x∈backupFixed (S:=E.roster.templates) a) = _
  rw [ends_are_fixed]
  apply Bool.eq_iff_iff.mpr
  simp [atEnd]

def pairMultiplicity (x y : Fin (hostOrder b)) :=
  count (List.finRange t) (fun a => atEnd E a x && atEnd E a y)

def scatteredEnds (r : Nat) :=
  ∀ x y,x≠y → pairMultiplicity E x y≤r

theorem scattered_reuse {J : EBook I G t} {r : Nat}
    (origin : J.origin=E.origin) (s : scatteredEnds E r) : scatteredEnds J r := by
  cases E; cases J
  dsimp only at origin
  subst_vars
  exact s

theorem e_boundary {r : Nat} (r0 : 1≤r) (scat : scatteredEnds E r) :
    BulkBoundaryCap E.roster.templates r := by
  constructor
  · intro s x
    unfold count
    apply Nat.le_trans _ r0
    apply singleton_count_by_unique _ (List.nodup_finRange _)
    intro i j _ _ hi hj
    obtain ⟨a,f⟩ := Bool.and_eq_true_iff.mp hi
    obtain ⟨z,g⟩ := Bool.and_eq_true_iff.mp hj
    rw [fixed_end_mask] at f g
    exact endpoint_unique E ((of_decide_eq_true a).trans (of_decide_eq_true z).symm) f g
  · intro x y ne
    simp only [fixed_end_mask]
    exact scat x y ne

end BHPT.PathCase.StageG
