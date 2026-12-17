module
public import BHPT.PathCaseFCorrState

@[expose] public section

/-! Actual deterministic correction loop. Its decreasing measure
is the whole absolute discrepancy, and every transition produces
an original-ID receipt in the literal remaining graph. -/

namespace BHPT.PathCase.FProgram.CorrectionState
open SmallCore
variable {v g t : Nat} {J : FProgram v g t} {G : Graph v}
variable {side : Fin v→Bool} {P3 : List (Fin v×Fin v)}
variable {C reserve freeCap forcedCap rounds : Nat}

private theorem addInterior (P : J.Prefix G) (A : J.Entry G) (m : A.id∈P.left)
    (live : A.trace.edges⊆P.current.edges)
    (avoid : ∀ x,A.trace.interior x→x∉P.banned (J.guest A.id)) (x : Fin v) :
    (P.push A m live avoid).newUses x=P.newUses x+(@ite Nat (A.trace.interior x) (Classical.propDecidable _) 1 0) := by
  classical
  unfold Prefix.newUses
  change ((A::P.paid).countP fun a => @decide _ (Classical.propDecidable (a.trace.interior x)))=_
  rw [List.countP_cons]
  simp

private theorem strict_interior_index (p : Fin 12) (a : p≠0) (b : p≠11) :
    0<p.val ∧ p.val<11 := by
  have lo : p.val≠0 := fun h => a (Fin.ext h)
  have hi : p.val≠11 := fun h => b (Fin.ext h)
  have q := p.isLt
  omega

theorem extend_correction (S : J.CorrectionState G side P3 freeCap)
    (h : J.CorrectionStock G side P3 C reserve freeCap forcedCap rounds)
    (u w : Fin v) (same : side u=side w) (sep : u≠w)
    (positive : 2≤S.ledger.discrepancy side P3 u)
    (negative : S.ledger.discrepancy side P3 w≤ -2) :
    ∃ T : J.CorrectionState G side P3 freeCap,
      S.ledger.paid⊆T.ledger.paid ∧
      correctionDebt (T.ledger.discrepancy side P3)+4=correctionDebt (S.ledger.discrepancy side P3) := by
  classical
  let P := S.ledger
  change 2≤P.discrepancy side P3 u at positive
  change P.discrepancy side P3 w≤ -2 at negative
  obtain ⟨i,hi,U,W,Ux,Wx⟩ := S.choose_clean h u w sep
    (by change P.discrepancy side P3 u ≠ 0;omega)
    (by change P.discrepancy side P3 w ≠ 0;omega)
  let a := (J.ends i).1
  let b := (J.ends i).2
  let M := FPattern.corrections side a b u w same
  let sat := P.saturated S.marks freeCap
  let currentFree (x : Fin v) := J.free (J.guest i) x && !decide (x∈P.banned (J.guest i)++sat)
  let rest := (Hall.without (List.finRange t) (i::P.paid.map Entry.id)).map J.ends
  have sb : sat.length≤reserve :=
    P.saturated_size S.marks freeCap reserve rounds (S.paid_bound h) h.saturation
  have B : a≠u := by
    intro e
    have x := J.ends_occupied i a (by simp [a])
    rw [e,U] at x
    exact Bool.noConfusion x
  have C' : a≠w := by
    intro e
    have x := J.ends_occupied i a (by simp [a])
    rw [e,W] at x
    exact Bool.noConfusion x
  have D : b≠u := by
    intro e
    have x := J.ends_occupied i b (by simp [b])
    rw [e,U] at x
    exact Bool.noConfusion x
  have E : b≠w := by
    intro e
    have x := J.ends_occupied i b (by simp [b])
    rw [e,W] at x
    exact Bool.noConfusion x
  obtain ⟨R,first,last,pos,neg,free,stock,changeD⟩ := M.install_supported P.current P3 rest currentFree
    (J.apart i) B C' D E sep (J.visible i) (.inl rfl) (.inr (.inl rfl))
    (.inr (.inr U)) (.inr (.inr W)) (fun _ hm => .inr (.inr (Bool.and_eq_true_iff.mp hm).1))
    (fun k _ Y Yd Yl => P.room_after M.pattern i side (side u) C reserve h.menus sat sb k Y Yd Yl)
  let lift := P.lift R
  have epos : lift.interior u :=
    ⟨M.pos,(strict_interior_index M.pos (M.pattern.forced_distinct M.positive M.negative).2.1
       (M.pattern.forced_distinct M.positive M.negative).2.2.1).1,
       (strict_interior_index M.pos (M.pattern.forced_distinct M.positive M.negative).2.1
        (M.pattern.forced_distinct M.positive M.negative).2.2.1).2,pos⟩
  have eneg : lift.interior w :=
    ⟨M.neg,(strict_interior_index M.neg (M.pattern.forced_distinct M.positive M.negative).2.2.2.1
       (M.pattern.forced_distinct M.positive M.negative).2.2.2.2).1,
       (strict_interior_index M.neg (M.pattern.forced_distinct M.positive M.negative).2.2.2.1
        (M.pattern.forced_distinct M.positive M.negative).2.2.2.2).2,neg⟩
  have interior_slot (x : Fin v) (hx : lift.interior x) :
      (J.free (J.guest i) x=true ∧ x∉P.banned (J.guest i)) ∧
      (x≠u → x≠w → x∉sat) := by
    obtain ⟨k,lo,hi,e⟩ := hx
    change R.site k=x at e
    by_cases h : k∈M.pattern.fixedList
    · rcases (M.name k).mp h with q|q|q|q
      · have j := congrArg (fun a : Fin 12 => a.val) q
        change k.val=0 at j
        omega
      · have j := congrArg (fun a : Fin 12 => a.val) q
        change k.val=11 at j
        omega
      · rw [q,pos] at e
        subst x
        exact ⟨⟨U,Ux⟩,fun n _ => False.elim (n rfl)⟩
      · rw [q,neg] at e
        subst x
        exact ⟨⟨W,Wx⟩,fun _ n => False.elim (n rfl)⟩
    · have hit := free k h
      rw [e] at hit
      change (J.free (J.guest i) x && !decide (x∈P.banned (J.guest i)++sat))=true at hit
      have y := Bool.and_eq_true_iff.mp hit
      have no : x∉P.banned (J.guest i)++sat := by simpa using y.2
      exact ⟨⟨y.1,fun p => no (List.mem_append_left _ p)⟩,fun _ _ p => no (List.mem_append_right _ p)⟩
  have dir : (lift.site 0=a ∧ lift.site 11=b) ∨
      (lift.site 0=b ∧ lift.site 11=a) := by
    change (R.site 0=a ∧ R.site 11=b) ∨ (R.site 0=b ∧ R.site 11=a)
    cases k : M.rev
    · exact .inl ⟨by simpa [FPattern.CorrectionMode.start,k] using first,
        by simpa [FPattern.CorrectionMode.stop,k] using last⟩
    · exact .inr ⟨by simpa [FPattern.CorrectionMode.start,k] using first,
        by simpa [FPattern.CorrectionMode.stop,k] using last⟩
  let A : J.Entry G := ⟨i,lift,dir,fun x e => (interior_slot x e).1.1⟩
  have m : A.id∈P.left := hi
  have e : A.trace.edges=R.edges := Run.lift_edges R P.current_sub
  have live : A.trace.edges⊆P.current.edges := e.symm ▸ R.edges_sub
  have av (x : Fin v) (h : A.trace.interior x) : x∉P.banned (J.guest A.id) :=
    (interior_slot x h).1.2
  let Q := P.push A m live av
  have rest' : Q.remainderJobs=rest := rfl
  have changed (x : Fin v) : Q.discrepancy side P3 x=P.discrepancy side P3 x-
        (if x=u then 2 else if x=w then -2 else 0) := by
    rw [show Q.discrepancy side P3 x =
      FDiscrepancy side (GraphRemainder P.current R.edges) P3 Q.remainderJobs x from
        P.replace_discrepancy A m live av R e side P3 x,rest',changeD]
    rw [←rest']
    rw [P.old_discrepancy_as_cons A m live av side P3 x]
  have debt' := debt_decreases (P.discrepancy side P3) (Q.discrepancy side P3) u w sep positive negative changed
  let marks := (u,w)::S.marks
  let use (x : Fin v) : Nat := if A.trace.interior x then 1 else 0
  let fix (x : Fin v) : Nat := point x u+point x w
  have newUses (x : Fin v) : Q.newUses x=P.newUses x+use x := addInterior P A m live av x
  have fixedUses (x : Fin v) : Prefix.forcedUses marks x=Prefix.forcedUses S.marks x+fix x := by
    change fix x+(Prefix.forcedUses S.marks x)=Prefix.forcedUses S.marks x+fix x
    exact Nat.add_comm _ _
  have dominates (x : Fin v) : fix x≤use x := by
    by_cases h : x=u
    · subst x
      have eP : A.trace.interior u := epos
      simp [fix,use,point,sep,eP]
    by_cases k : x=w
    · subst x
      have eN : A.trace.interior w := eneg
      simp [fix,use,point,sep.symm,eN]
    · simp [fix,point,h,k]
  have cover (x : Fin v) : Prefix.forcedUses marks x≤Q.newUses x := by
    rw [newUses,fixedUses]
    exact Nat.add_le_add (S.covered x) (dominates x)
  have freeCap' (x : Fin v) : Q.freeUses marks x≤freeCap := by
    have ob := S.free_bound x
    have old := S.covered x
    unfold Prefix.freeUses at ob ⊢
    change P.newUses x-Prefix.forcedUses S.marks x≤freeCap at ob
    change Prefix.forcedUses S.marks x≤P.newUses x at old
    rw [newUses,fixedUses]
    by_cases hu : x=u
    · subst x
      have eP : A.trace.interior u := epos
      simp [fix,use,point,sep,eP]
      omega
    by_cases hw : x=w
    · subst x
      have eN : A.trace.interior w := eneg
      simp [fix,use,point,sep.symm,eN]
      omega
    by_cases hv : A.trace.interior x
    · have outside := (interior_slot x hv).2 hu hw
      have r : P.freeUses S.marks x<freeCap := by
        have e : ¬freeCap≤P.freeUses S.marks x := fun e => outside
          (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true e⟩)
        omega
      unfold Prefix.freeUses at r
      simp [fix,use,point,hu,hw,hv]
      omega
    · simpa [fix,use,point,hu,hw,hv] using ob
  have fixedCap' (x : Fin v) : (Q.discrepancy side P3 x).natAbs+2*Prefix.forcedUses marks x =
      ((Prefix.initial (J:=J) (G:=G)).discrepancy side P3 x).natAbs := by
    have h := S.fixed_exact x
    change (P.discrepancy side P3 x).natAbs+2*Prefix.forcedUses S.marks x=_ at h
    rw [changed,fixedUses]
    by_cases a : x=u
    · subst x
      simp [fix,point,sep]
      omega
    by_cases b : x=w
    · subst x
      simp [fix,point,sep.symm]
      omega
    · simpa [fix,point,a,b] using h
  have countCap' : correctionDebt (Q.discrepancy side P3)+4*Q.paid.length=
      correctionDebt ((Prefix.initial (J:=J) (G:=G)).discrepancy side P3) := by
    have d := S.count_exact
    change correctionDebt (P.discrepancy side P3)+4*P.paid.length=_ at d
    change correctionDebt (Q.discrepancy side P3)+4*(P.paid.length+1)=_
    omega
  let T : J.CorrectionState G side P3 freeCap :=
    ⟨Q,marks,cover,freeCap',fixedCap',countCap',fun z =>
      (sideSum_preserved side _ _ u w sep same changed z).trans (S.balanced z),
      even_update _ _ u w S.even changed⟩
  exact ⟨T,fun _ q => List.mem_cons_of_mem _ q,debt'⟩

/-- Run the actual finite correction loop until every active value
vanishes. The fuel bounds the full whole-graph correction debt. -/
theorem finish (S : J.CorrectionState G side P3 freeCap)
    (h : J.CorrectionStock G side P3 C reserve freeCap forcedCap rounds) :
    ∃ T : J.CorrectionState G side P3 freeCap, S.ledger.paid⊆T.ledger.paid ∧
      ∀ x,T.ledger.discrepancy side P3 x=0 := by
  have aux (k : Nat) : ∀ P : J.CorrectionState G side P3 freeCap,
      correctionDebt (P.ledger.discrepancy side P3)≤k →
      ∃ Q : J.CorrectionState G side P3 freeCap, P.ledger.paid⊆Q.ledger.paid ∧
        ∀ x,Q.ledger.discrepancy side P3 x=0 := by
    induction k with
    | zero =>
      intro P l
      by_cases h0 : ∀ x,P.ledger.discrepancy side P3 x=0
      · exact ⟨P,fun _ q => q,h0⟩
      · have z : ∃ x,P.ledger.discrepancy side P3 x≠0 := Classical.not_forall.mp h0
        obtain ⟨u,w,eq,ne,p,n⟩ := opposite_sites side _ P.balanced P.even z
        obtain ⟨Q,_,d⟩ := P.extend_correction h u w eq ne p n
        omega
    | succ k ih =>
      intro P l
      by_cases h0 : ∀ x,P.ledger.discrepancy side P3 x=0
      · exact ⟨P,fun _ q => q,h0⟩
      · have z : ∃ x,P.ledger.discrepancy side P3 x≠0 := Classical.not_forall.mp h0
        obtain ⟨u,w,eq,ne,p,n⟩ := opposite_sites side _ P.balanced P.even z
        obtain ⟨Q,m,d⟩ := P.extend_correction h u w eq ne p n
        obtain ⟨R,sub,zero⟩ := ih Q (by omega)
        exact ⟨R,fun _ z => sub (m z),zero⟩
  exact aux _ S (Nat.le_refl _)

end BHPT.PathCase.FProgram.CorrectionState
