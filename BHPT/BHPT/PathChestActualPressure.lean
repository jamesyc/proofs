module
public import BHPT.PathChestProbeEResult
public import BHPT.AtomBulkFinishDimension

@[expose] public section

/-! Exact physical-block mean of the weighted menu, before any
selection or repair. Every legal E candidate pays its original
word's block bill, regardless of how its vertices were chosen. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.SmallCore BHPT.Nibble BHPT.Coins NativeSplit

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

theorem candidate_site_side (a : Fin t) (R : AtomRealization (E.roster.templates a))
    (ok : E.roster.positionLegal ⟨a,R⟩) (i : Fin 8) :
    E.side (((E.roster.job a).run R).site i)=(E.word a).bit i := by
  by_cases h0 : i.val=0
  · have e : i=0 := Fin.ext h0
    subst i
    have e := Piece.run_start (E.roster.job a) R
    change ((E.roster.job a).run R).site (0:Fin 8)=E.start a at e
    rw [e]
    simpa only [EBook.roster,EBook.start,EFlip.SevenWord.bit,ite_true] using E.startSide a
  by_cases h7 : i.val=7
  · have e : i=Fin.last 7 := Fin.ext h7
    subst i
    have e := Piece.run_finish (E.roster.job a) R
    change ((E.roster.job a).run R).site (Fin.last 7)=E.stop a at e
    rw [e]
    have w : (E.word a).bit (Fin.last 7)=(E.word a).a7 := by generalize E.word a=Q; rfl
    rw [w]
    exact E.stopSide a
  let f : Fin 6 := ⟨i.val-1,by have e := i.isLt; omega⟩
  have idx : f.val+1=i.val := by dsimp [f]; omega
  have site : ((E.roster.job a).run R).site i = R.atFree f := by
    change R.embedding.toFun (lineLabel 6 i) = R.embedding.toFun (Fin.castAdd 2 f)
    apply congrArg R.embedding.toFun
    apply Fin.ext
    rw [lineLabel,dite_eq_right h0,dite_eq_right h7]
    rfl
  rw [site]
  have hit := ok f
  change (E.side (R.atFree f) == (E.word a).bit ⟨f.val+1,_⟩)=true at hit
  rw [beq_iff_eq] at hit
  rw [hit,show (⟨f.val+1,_⟩:Fin 8)=i from Fin.ext idx]

theorem candidate_diag (a : AtomChoice E.roster.templates)
    (ok : E.roster.positionLegal a) (s : Bool) :
    (a.edges.map (E.edgeDiagonal s)).sum=(E.word a.1).diag s := by
  change (a.2.edges.map _).sum=_
  rw [←Piece.run_edges (E.roster.job a.1) a.2]
  unfold Run.edges
  rw [List.map_map,←EFlip.SevenWord.diag_from_bits]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change Fin 7 at i
  let q : Run G 7 := (E.roster.job a.1).run a.2
  change E.edgeDiagonal s (q.edge i)= EFlip.diagonal s ((E.word a.1).bit i.castSucc) ((E.word a.1).bit i.succ)
  have es := q.edge_ends i
  have w (p : Fin 8) : E.side (q.site p)=(E.word a.1).bit p := candidate_site_side E a.1 a.2 ok p
  unfold EBook.edgeDiagonal
  rcases es with es|es <;> rw [es.1,es.2,w,w]
  all_goals unfold EFlip.diagonal; grind

private theorem cast_sum (W : List α) (f : α→Int) :
    (((W.map f).sum:Int):Rat) = (W.map (fun x => (f x:Rat))).sum := by
  induction W with
  | nil => rfl
  | cons u W ih => simp only [List.map_cons,List.sum_cons,Rat.intCast_add,ih]

/-- Fubini on the actual finite table; each physical edge is billed
once even when its two ends appear in opposite orientations. -/
theorem weighted_edge_stock (T : List (AtomChoice E.roster.templates))
    (w : Fin T.length→Rat) (f : Edge (hostOrder b)→Rat) :
    (G.edges.map fun x => baseLoad T w (physicalToken t x)*f x).sum =
      ((List.finRange T.length).map fun i => w i*((T[i.val].edges.map f).sum)).sum := by
  classical
  let W := List.finRange T.length
  let z (x : Edge (hostOrder b)) (i : Fin T.length) := if x∈T[i.val].edges then w i*f x else 0
  have left (x : Edge (hostOrder b)) : baseLoad T w (physicalToken t x)*f x =
      (W.map (z x)).sum := by
    rw [baseLoad,bulk_stock_fibre,eventMass,Rat.mul_comm,←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have e : physicalToken t x∈T[i.val].2.footprint T[i.val].1 ↔ x∈T[i.val].edges :=
      T[i.val].2.exact_physical _ _
    by_cases hit : x∈T[i.val].edges <;> simp [e,hit,z,Rat.mul_comm]
  rw [List.map_congr_left (fun x _ => left x),rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have sub : T[i.val].edges⊆G.edges := by
    intro x hx
    change x∈T[i.val].2.edges at hx
    exact ((E.roster.job T[i.val].1).run T[i.val].2).edges_sub
      ((Piece.run_edges _ _).symm ▸ hx)
  have per : (G.edges.filter fun x => decide (x∈T[i.val].edges)).Perm T[i.val].edges := by
    apply (List.perm_ext_iff_of_nodup (G.nodup.filter _) T[i.val].2.edges_distinct).mpr
    intro x
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨sub m,m⟩⟩
  change (G.edges.map (fun x => if x∈T[i.val].edges then w i*f x else 0)).sum = _
  have eq (x : Edge (hostOrder b)) : (if x∈T[i.val].edges then w i*f x else 0) =
      (if (decide (x∈T[i.val].edges)) = true then w i*f x else 0) := by simp
  rw [List.map_congr_left (fun x _ => eq x)]
  rw [←sum_filter_as_ite,rat_sum_map_scale,rat_sum_perm per]

theorem diagonal_pressure (T : List (AtomChoice E.roster.templates))
    (w : Fin T.length→Rat) (unit : ∀ a,atomRawMass T a w=1)
    (ok : ∀ a∈T,E.roster.positionLegal a) (s : Bool) :
    (G.edges.map fun x => baseLoad T w (physicalToken t x)*(E.edgeDiagonal s x:Rat)).sum
      = (E.debit s : Rat) := by
  rw [weighted_edge_stock E]
  let a (i : Fin t) := ((E.word i).diag s:Rat)
  let W := List.finRange T.length
  have point (i : Fin T.length) :
      (T[i.val].edges.map (fun x => (E.edgeDiagonal s x:Rat))).sum = a T[i.val].1 := by
    rw [←cast_sum, candidate_diag E _ (ok _ (List.getElem_mem i.isLt))]
  simp only [point]
  have h := (bulk_disintegrate T (fun i => w i*a T[i.val].1)
    (List.finRange t) (List.nodup_finRange _))
  unfold eventMass at h
  simp only [List.mem_finRange,ite_true] at h
  rw [←h]
  unfold EBook.debit
  rw [cast_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have k (x : Fin T.length) (m : x∈jobCandidateIDs T i) : T[x.val].1=i := by
    have q := (List.mem_filter.mp m).2
    exact (of_decide_eq_true q).symm
  rw [List.map_congr_left (fun x hx => congrArg (fun v => w x*a v) (k x hx))]
  have eq : (fun x => w x*a i)=(fun x => a i*w x) := funext (fun x => Rat.mul_comm _ _)
  rw [eq,rat_sum_map_scale]
  change a i * atomRawMass T i w = a i
  rw [unit i,Rat.mul_one]

theorem MenuPlan.diagonal_vacancy {d k : Nat} {Δ : Rat}
    (M : MenuPlan E.roster.templates d k Δ)
    (ok : ∀ a∈M.T,E.roster.positionLegal a) (s : Bool) :
    (G.edges.map fun x => remain M.T M.w (physicalToken t x)*(E.edgeDiagonal s x:Rat)).sum
      = (owed E s:Rat) := by
  let f := fun x : Edge (hostOrder b) => (E.edgeDiagonal s x:Rat)
  let y := fun x : Edge (hostOrder b) => remain M.T M.w (physicalToken t x)*f x
  have eq (x : Edge (hostOrder b)) :
      y x=f x - baseLoad M.T M.w (physicalToken t x)*f x := by
    unfold y remain
    rw [Rat.sub_eq_add_neg,Rat.add_mul,Rat.one_mul,Rat.neg_mul,←Rat.sub_eq_add_neg]
  have ledger : (G.edges.map y).sum = ((edgeDiag E.side G.edges s-E.debit s:Int):Rat) := by
    rw [List.map_congr_left (fun x _ => eq x),rat_sum_map_sub,diagonal_pressure E M.T M.w M.unit ok]
    simp only [edgeDiag,Rat.intCast_sub,cast_sum,f,EBook.edgeDiagonal]
  have good (x : Edge (hostOrder b)) : 0≤y x := by
    apply Rat.mul_nonneg (Rat.le_trans (Rat.le_of_lt M.τ0) (StageG.MenuPlan.physical_survival M x))
    unfold f EBook.edgeDiagonal EFlip.diagonal
    split <;> decide
  have nonneg : 0≤(G.edges.map y).sum := by
    induction G.edges with
    | nil => exact Rat.le_refl
    | cons x L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Rat.add_nonneg (good x) ih
  rw [ledger] at nonneg
  have nn : 0≤edgeDiag E.side G.edges s-E.debit s := Rat.intCast_le_intCast.mp nonneg
  change (G.edges.map y).sum = _
  rw [ledger,owed,←Rat.intCast_natCast,Int.toNat_of_nonneg nn]

theorem MenuPlan.total_vacancy {d k : Nat} {Δ : Rat}
    (M : MenuPlan E.roster.templates d k Δ) :
    (G.edges.map fun x => remain M.T M.w (physicalToken t x)).sum =
      (G.edges.length:Rat)-7*t := by
  have w := weighted_edge_stock E M.T M.w (fun _ => 1)
  have bill (i : Fin M.T.length) : M.T[i.val].edges.length=7 := by
    let a := M.T[i.val]
    let R : Run G 7 := (E.roster.job a.1).run a.2
    have p : R.edges = a.edges := Piece.run_edges _ _
    rw [←p]
    simp [Run.edges]
  simp only [Rat.mul_one,rat_sum_const,bill,Rat.natCast_ofNat] at w
  have eq : (fun i => M.w i*7)=(fun i => (7:Rat)*M.w i) := funext (fun _ => Rat.mul_comm _ _)
  rw [eq,rat_sum_map_scale] at w
  have h := bulk_disintegrate M.T M.w (List.finRange t) (List.nodup_finRange _)
  unfold eventMass at h
  simp only [List.mem_finRange,ite_true] at h
  change ((List.finRange t).map fun a => atomRawMass M.T a M.w).sum = _ at h
  simp only [M.unit,rat_sum_const,List.length_finRange,Rat.mul_one] at h
  rw [←h] at w
  simp only [remain,rat_sum_map_sub,rat_sum_const,Rat.mul_one,w]

/-- The physical menu leaves an exact crossing mean as well. The
Nat subtractions in the planned crossing stock do not truncate. -/
theorem MenuPlan.crossing_vacancy {d k : Nat} {Δ : Rat}
    (M : MenuPlan E.roster.templates d k Δ) (ok : ∀ a∈M.T,E.roster.positionLegal a) :
    (G.edges.map fun x => remain M.T M.w (physicalToken t x) *
       (if E.side x.low=E.side x.high then 0 else 1)).sum = (transverse E:Rat) := by
  let w := fun x : Edge (hostOrder b) => remain M.T M.w (physicalToken t x)
  let f := fun x : Edge (hostOrder b) => w x*(if E.side x.low=E.side x.high then 0 else 1)
  have eq (x : Edge (hostOrder b)) : f x=w x-w x*(E.edgeDiagonal false x:Rat)-
      w x*(E.edgeDiagonal true x:Rat) := by
    unfold f EBook.edgeDiagonal EFlip.diagonal
    cases E.side x.low <;> cases E.side x.high <;> simp <;> grind only
  have cost : (G.edges.map f).sum =
      (G.edges.length:Rat)-7*t-(owed E false:Rat)-(owed E true:Rat) := by
    rw [List.map_congr_left (fun x _ => eq x),rat_sum_map_sub,rat_sum_map_sub]
    change (G.edges.map (fun x => remain M.T M.w (physicalToken t x))).sum -
      (G.edges.map (fun x => remain M.T M.w (physicalToken t x)*(E.edgeDiagonal false x:Rat))).sum -
      (G.edges.map (fun x => remain M.T M.w (physicalToken t x)*(E.edgeDiagonal true x:Rat))).sum = _
    rw [MenuPlan.total_vacancy E M,MenuPlan.diagonal_vacancy E M ok false,
      MenuPlan.diagonal_vacancy E M ok true]
  have good (x : Edge (hostOrder b)) : 0≤f x := by
    apply Rat.mul_nonneg (Rat.le_trans (Rat.le_of_lt M.τ0) (MenuPlan.physical_survival M x))
    split <;> decide
  have nn : 0≤(G.edges.map f).sum := by
    induction G.edges with
    | nil => exact Rat.le_refl
    | cons x L ih => exact Rat.add_nonneg (good x) ih
  rw [cost] at nn
  have nz : 7*t+owed E false+owed E true≤G.edges.length := by
    apply Rat.natCast_le_natCast.mp
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind only
  have cut : transverse E + (7*t+owed E false+owed E true)=G.edges.length := by
    unfold transverse
    omega
  have eqn := congrArg (fun i : Nat => (i:Rat)) cut
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at eqn
  change (G.edges.map f).sum = _
  rw [cost]
  grind only

end BHPT.PathCase.StageG
