module
public import BHPT.PathCaseEQuotaJoin
public import BHPT.PathCasePaidPieces
public import BHPT.PathCaseTestTransfer

@[expose] public section

/-! Actual seven-edge requests in E. The repaired word fixes their
physical side positions and therefore the exact edge-block debit;
matching fills actual paths, not independent abstract side edges. -/

namespace BHPT.PathCase
open BHPT.AtomPrep BHPT.SmallCore

variable {m n t : Nat} {Fam : Family m} {B : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C n} {G : Graph (hostOrder n)}

namespace EFlip.SevenWord

def bit (W : SevenWord) (i : Fin 8) : Bool :=
  if i=0 then W.a0 else if i=1 then W.a1 else if i=2 then W.a2 else if i=3 then W.a3
  else if i=4 then W.a4 else if i=5 then W.a5 else if i=6 then W.a6 else W.a7

theorem diag_from_bits (W : SevenWord) (s : Bool) :
    ((List.finRange 7).map fun i => diagonal s (W.bit i.castSucc) (W.bit i.succ)).sum =
      W.diag s := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := W
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> cases s <;> decide

end EFlip.SevenWord

structure EBook (A : Exterior C n) (G : Graph (hostOrder n)) (t : Nat) where
  sub : G.edges⊆A.residual.edges
  origin : Fin t→CropAddress C
  unique : ∀ {i j},origin i=origin j→i=j
  seven : ∀ a,((C (origin a).1).kind (origin a).2).length=7
  free : Fin m→Fin (hostOrder n)→Bool
  oldForbidden : ∀ i x,¬(C i).cutInterior x→free i (A.image i x)=false
  side : Fin (hostOrder n)→Bool
  word : Fin t→EFlip.SevenWord
  startSide : ∀ a,side (A.image (origin a).1 (((C (origin a).1).request (origin a).2).site 0)) =
    (word a).a0
  stopSide : ∀ a,side (A.image (origin a).1 (((C (origin a).1).request (origin a).2).site
    (Fin.last ((C (origin a).1).kind (origin a).2).length))) = (word a).a7

namespace EBook
variable (J : EBook A G t)

def start (a : Fin t) : Fin (hostOrder n) :=
  A.image (J.origin a).1 (((C (J.origin a).1).request (J.origin a).2).site 0)
def stop (a : Fin t) : Fin (hostOrder n) :=
  A.image (J.origin a).1 (((C (J.origin a).1).request (J.origin a).2).site
    (Fin.last ((C (J.origin a).1).kind (J.origin a).2).length))

theorem apart (a : Fin t) : J.start a≠J.stop a := by
  intro e
  have h := (C (J.origin a).1).keeps_endpoints (J.origin a).2
  have z := ((C (J.origin a).1).request (J.origin a).2).inj (A.injective _ _ _ h.1 h.2 e)
  have q := congrArg Fin.val z
  change 0=((C (J.origin a).1).kind (J.origin a).2).length at q
  rw [J.seven] at q
  omega

def roster : PieceRoster G m t where
  free _ := 6
  job a := ⟨(J.origin a).1,J.start a,J.stop a,J.apart a,J.free (J.origin a).1,
    fun i x => J.side x == (J.word a).bit ⟨i.val+1,by have h := i.isLt; omega⟩⟩

variable (P : PaidOrdinaryAtoms J.roster.templates)

noncomputable def installed (a : Fin t) : Run G 7 := J.roster.paidRun P a

theorem site_side (ok : ∀ R∈P.choices,J.roster.positionLegal R) (a : Fin t) (i : Fin 8) :
    J.side ((J.installed P a).site i)=(J.word a).bit i := by
  by_cases l : i.val=0
  · have q : i=0 := Fin.ext l
    subst i
    have e := J.roster.paid_start P a
    change (J.installed P a).site 0=J.start a at e
    rw [e]
    simpa only [start,EFlip.SevenWord.bit,ite_true] using J.startSide a
  · by_cases r : i.val=7
    · have q : i=Fin.last 7 := Fin.ext r
      subst i
      have e := J.roster.paid_stop P a
      change (J.installed P a).site (Fin.last 7)=J.stop a at e
      rw [e]
      have want : (J.word a).bit (Fin.last 7)=(J.word a).a7 := by
        generalize J.word a=R
        rfl
      rw [want]
      exact J.stopSide a
    · let f : Fin 6 := ⟨i.val-1,by have e := i.isLt; omega⟩
      have e : (⟨f.val+1,by have y := f.isLt; omega⟩:Fin 8)=i := Fin.ext (by
        change i.val-1+1=i.val
        omega)
      have h := J.roster.preserves_position P ok a f
      change (J.side ((J.installed P a).site ⟨f.val+1,_⟩) ==
        (J.word a).bit ⟨f.val+1,_⟩)=true at h
      rwa [e,beq_iff_eq] at h

def edgeDiagonal (s : Bool) (e : Edge (hostOrder n)) : Int :=
  EFlip.diagonal s (J.side e.low) (J.side e.high)

theorem installed_diag (ok : ∀ R∈P.choices,J.roster.positionLegal R) (a : Fin t) (s : Bool) :
    (((J.installed P a).edges).map (J.edgeDiagonal s)).sum=(J.word a).diag s := by
  unfold Run.edges
  rw [List.map_map,←EFlip.SevenWord.diag_from_bits]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have u := (J.installed P a).edge_ends i
  simp only [edgeDiagonal,Function.comp_apply]
  rcases u with u|u <;> rw [u.1,u.2,J.site_side P ok,J.site_side P ok]
  all_goals unfold EFlip.diagonal; grind

def paid : List (Edge (hostOrder n)) := P.choices.flatMap AtomChoice.edges

theorem paid_sub : J.paid P⊆G.edges := by
  intro e he
  obtain ⟨f,_,h⟩ := List.mem_flatMap.mp he
  exact ((J.roster.job f.1).run f.2).edges_sub ((Piece.run_edges _ _).symm ▸ h)

def after : Graph (hostOrder n) := GraphRemainder G (J.paid P)

theorem ledger : (J.paid P++(J.after P).edges).Perm G.edges :=
  Hall.perm_without G.nodup P.edgesDistinct (J.paid_sub P)

end EBook
end BHPT.PathCase
