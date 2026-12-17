module
public import BHPT.PathChestPressureFixed

@[expose] public section

/-! Stage E slot prices on the very same complete table as the physical
prices. An interior slot away from the ends costs one free label; the
first and last slots require one genuine incident host edge in addition. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BulkPattern
variable {v g : Nat} {G : Graph v} (J : Piece G g 6) (i : Fin 6) (x : Fin v)

def slotLock := [(Piece.inside i,x)]

theorem slot_rank :
    freeRank (slotLock i x)=(if i=0 ∨ i=5 then 1 else 0) := by
  have h : ∀ j : Fin 6,(exposed (PathMenu.line 7) [Piece.inside j] [0,Fin.last 7]).length =
      (if j=0 ∨ j=5 then 1 else 0) := by decide
  exact h i

theorem slot_read (R : AtomRealization J.template) :
    fits (single 6 i.val x) R.tuple = decide ((J.run R).site (Piece.inside i)=x) := by
  have s : R.tuple.length=6 := R.tuple_length
  have h : i.val<R.tuple.length := by rw [s]; exact i.isLt
  have e := fits_single R.tuple i.val x h
  rw [List.getElem?_eq_getElem h] at e
  have k : R.tuple[i.val]=(J.run R).site (Piece.inside i) := by
    simp only [AtomRealization.tuple,List.getElem_ofFn]
    have z : lineLabel 6 (Piece.inside i) = Fin.castAdd 2 i := by
      have z : i.val+1≠7 := by omega
      apply Fin.ext
      simp [lineLabel,Piece.inside,z]
    change _ = R.embedding.toFun (lineLabel 6 (Piece.inside i))
    rw [z]
  rw [k,s] at e
  simpa only [Option.some.injEq] using e

theorem slot_count :
    ((J.actualCandidates (by decide)).countP fun R => fits (single 6 i.val x) R.tuple) =
      (J.schedule (by decide)).table.countP (fun E => fitsLock (slotLock i x) E.toFun) := by
  let p := fun P : Edge.Embedding 8 v => fitsLock (slotLock i x) P.toFun
  rw [Piece.actualCandidates,List.countP_map]
  have q := List.countP_attach (l:=(J.schedule (by decide)).table) (p:=p)
  rw [←q]
  apply List.countP_congr
  intro k _
  simp only [Function.comp_def,p,slot_read,Piece.tableAtom_label,slotLock,fitsLock,
    List.all_cons,List.all_nil,Bool.and_true]

theorem slot_legal (U : Edge.Embedding 8 v) (m : U∈(J.schedule (by decide)).table)
    (matchX : fitsLock (slotLock i x) U.toFun=true) :
    Good (PathMenu.line 7) G J.pool (slotLock i x++J.outerSites) ∧ J.free x=true ∧
      (i=0→G.Adj x J.start) ∧ (i=5→G.Adj x J.stop) := by
  obtain ⟨p,e,t⟩ := ((J.schedule (by decide)).table_spec _).mp m
  simp only [slotLock,fitsLock,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq] at matchX
  subst x
  have inPool := p (Piece.inside i)
  have a : U.toFun 0=J.start := t (0,J.start) (by simp [Piece.schedule,Piece.outerSites])
  have z : U.toFun (Fin.last 7)=J.stop :=
    t (Fin.last 7,J.stop) (by simp [Piece.schedule,Piece.outerSites])
  have own : Piece.inside i∈(J.schedule (by decide)).next :=
    List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have notold (s : Fin 8×Fin v) (m : s∈J.outerSites) : Piece.inside i≠s.1 := by
    exact (List.nodup_append.mp (J.schedule (by decide)).positions).2.2 _
      own _ (List.mem_map.mpr ⟨s,m,rfl⟩)
  refine ⟨?_, ((J.pool_inside i _).mp inPool).1,?_,?_⟩
  · apply (J.outer_good (by decide)).grow
    · intro h
      obtain ⟨s,m,eq⟩ := List.mem_map.mp h
      exact notold _ m eq.symm
    apply (legalChoices_mem _ _ _ _ _ _).mpr
    refine ⟨inPool,?_,?_⟩
    · intro h
      obtain ⟨s,m,eq⟩ := List.mem_map.mp h
      exact notold _ m (U.injective (eq.symm.trans (t s m).symm))
    · intro r hr adj
      rw [←t r hr]
      exact e _ _ adj
  · rintro rfl
    rw [←a]
    exact G.adj_symm (e _ _ (PathMenu.line_step 7 0))
  · rintro rfl
    rw [←z]
    exact e _ _ (PathMenu.line_step 7 6)

noncomputable def toll (p q : Rat) : Rat :=
  if J.free x then
    if i=0 then q*tally (G.Adj x J.start)
    else if i=5 then q*tally (G.Adj x J.stop) else p
  else 0

theorem toll_nn {p q : Rat} (hp : 0≤p) (hq : 0≤q) : 0≤toll J i x p q := by
  have h₁ := Rat.mul_nonneg hq (RoleFrame.tally_range (G.Adj x J.start)).1
  have h₂ := Rat.mul_nonneg hq (RoleFrame.tally_range (G.Adj x J.stop)).1
  unfold toll
  split <;> grind only

theorem slot_price_band {w d l h : Rat} (H : PoolWindow J w d l h) :
    lockMass J (slotLock i x) ≤ toll J i x (lockPrice w d h l 1 0) (lockPrice w d h l 1 1) := by
  by_cases ok : ∃ U∈(J.schedule (by decide)).table,fitsLock (slotLock i x) U.toFun=true
  · obtain ⟨U,m,hit⟩ := ok
    obtain ⟨legal,q,a,z⟩ := slot_legal J i x U m hit
    have owns : (slotLock i x).map Prod.fst ⊆ (J.schedule (by decide)).next := by
      intro f k
      have eq : f=Piece.inside i := List.mem_singleton.mp k
      exact List.mem_map.mpr ⟨i,List.mem_finRange _,eq.symm⟩
    have u := (lock_band J H _ owns legal).2
    rw [slot_rank,show (slotLock i x).length=1 from rfl] at u
    unfold toll
    rw [ite_eq_left q]
    by_cases hi : i=0
    · simpa [hi,a hi,tally] using u
    by_cases hi' : i=5
    · simpa [hi,hi',z hi',tally] using u
    simpa [hi,hi'] using u
  · have e : (J.schedule (by decide)).table.countP
        (fun U => fitsLock (slotLock i x) U.toFun)=0 :=
      List.countP_eq_zero.mpr (fun U m h => ok ⟨U,m,h⟩)
    rw [lockMass,Schedule.uniform,e,Rat.natCast_ofNat,Rat.div_def,Rat.zero_mul]
    exact toll_nn J i x (Rat.le_of_lt (lock_price_pos H.w0 H.d0 H.h0 H.l0 1 0))
      (Rat.le_of_lt (lock_price_pos H.w0 H.d0 H.h0 H.l0 1 1))

noncomputable def endsTouch : Rat := tally (G.Adj x J.start) + tally (G.Adj x J.stop)

theorem six_slot_tolls (p q : Rat) :
    ((List.finRange 6).map fun k => toll J k x p q).sum =
      if J.free x then p*4 + q*endsTouch J x else 0 := by
  rw [show List.finRange 6=[0,1,2,3,4,5] by decide]
  cases h : J.free x <;>
    simp +decide [toll,h,endsTouch] <;> grind only

variable {b m t : Nat} {H : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I H t)

theorem slot_role_exact (a : Fin t) (k : Fin 6) (y : Fin (hostOrder b)) :
    E.roster.role (six_free E) a k y = lockMass (originPiece E a) (slotLock k y) := by
  let R := originPiece E a
  simp only [PieceRoster.role,PieceRoster.average_indicator]
  change ((((R.actualCandidates (by decide)).countP fun r => fits (single 6 k.val y) r.tuple):Nat):Rat)/
      (↑(R.actualCandidates (by decide)).length) = lockMass R (slotLock k y)
  rw [Piece.actualCandidates_length,slot_count]
  rfl

end BHPT.PathCase.StageG
