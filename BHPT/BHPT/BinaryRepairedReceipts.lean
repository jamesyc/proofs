module
public import BHPT.BinaryNormalization

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η ε : Rat}

theorem native_dir_same_reservation (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) (t : ActualTag R) (ω τ : Address v g→Bool)
    (eq : reservation ω=reservation τ) :
    (NativeExposureLabel.direction t).test L d0 d1 η1 ω=
      (NativeExposureLabel.direction t).test L d0 d1 η1 τ := by
  change score (nativeLocalTests L d0 d1 η1 (directionIndices t.val g) (fun _ => indices_direction_edge t.property)
    .direction) ω=score _ τ
  rw [native_local_terms_score,native_local_terms_score]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  have h := congrFun eq (z.2,z.1.arc.2)
  change ω (.inr (z.2,z.1.arc.2))=τ (.inr (z.2,z.1.arc.2)) at h
  simp only [LocalRead.bits,Term.slotBits,nativeTerm,takes,List.all_cons,List.all_nil,Bool.and_true]
  rw [h]

theorem repaired_receipts (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η0 : 0≤η) (η1 : η≤1) (ε0 : 0≤ε) (ω : Address v g→Bool) {D H F}
    (B : Orientation.Repair (sampleArcs R ω) D H F)
    (raw : ∀ j : NativeExposureLabel R g,Box (j.test L d0 d1 η1 ω-
      expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
        (j.test L d0 d1 η1)) ε)
    (enough : 2≤d*(v:Rat)) (u δ ζ : Rat)
    (touch : ((H+2*F:Nat):Rat)≤4*u*(v:Rat))
    (cap : η+ε+4*(4/(d*d*d))*u≤δ)
    (witnessFloor : ζ+ε+8*(4/(d*d*d))*u≤(d*d*d)*(nativeReserve d)*(nativeReserve d)/4) :
    RawReceipts R Q allow (correctedCoins ω B.flipped) a d δ ζ := by
  let Ω := correctedCoins ω B.flipped
  let M := 4/(d*d*d)
  have M0 : 0≤M := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.mul_pos (Rat.mul_pos d0 d0) d0)))
  have v0 : 0≤(v:Rat) := Rat.natCast_nonneg
  have vp : 0<(v:Rat) := by
    have n : v≠0 := by intro h; subst v; simp only [Rat.natCast_ofNat,Rat.mul_zero] at enough; grind
    exact Rat.natCast_pos.mpr (by omega)
  have iv := Rat.le_of_lt (Rat.inv_pos.mpr vp)
  have iq := Rat.div_mul_cancel (a := M) (Rat.ne_of_gt vp)
  have eqR : reservation Ω=reservation ω := rfl
  have bound : M/(v:Rat)*((H+2*F:Nat):Rat)≤4*M*u := by
    have h := Rat.mul_le_mul_of_nonneg_left touch (Rat.mul_nonneg M0 iv)
    grind
  have bound2 : 2*M/(v:Rat)*((H+2*F:Nat):Rat)≤8*M*u := by
    have e : 2*M/(v:Rat)*((H+2*F:Nat):Rat)=2*(M/(v:Rat)*((H+2*F:Nat):Rat)) := by
      simp only [Rat.div_def]
      grind
    rw [e]
    have h := Rat.mul_le_mul_of_nonneg_left bound (by decide : (0:Rat)≤2)
    grind
  have positive0 : 0≤4*M*u := by
    have h := Rat.mul_nonneg (Rat.mul_nonneg M0 iv)
      (Rat.natCast_nonneg (a := H+2*F))
    grind
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨y,i⟩ hq
    have receipts := raw (.request (i,y))
    change Box (score (nativeLocalTests L d0 d1 η1 (requestIndices R y i) (fun _ => indices_request_edge) .assignment) ω-
       expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
        (score (nativeLocalTests L d0 d1 η1 (requestIndices R y i) (fun _ => indices_request_edge) .assignment))) ε at receipts
    rw [request_stock_mean,←native_request_stock L d0 d1 η1] at receipts
    have l := L.request_sum (y,i) hq
    have drift := (corrected_request_drift L d0 d1 η1 ω B y i).weaken bound
    let new := nativeStock R Q allow Ω a d (fun t => decide ((assignmentTicket t).request=(y,i)))
    let old := nativeStock R Q allow ω a d (fun t => decide ((assignmentTicket t).request=(y,i)))
    change Box (new-old) _ at drift
    change Box (old-requestMass R a y i) ε at receipts
    change Box (new-1) δ
    have w := cap
    exact ⟨by have a₁ := receipts.1; have a₂ := drift.1; grind,by have a₁ := receipts.2; have a₂ := drift.2; grind⟩
  · intro e he
    obtain ⟨phys,hp,rfl⟩ := List.mem_map.mp he
    let t : ActualTag R := ⟨(phys,Ω (.inl phys)),hp⟩
    have receipt := raw (.direction t)
    change Box ((NativeExposureLabel.direction t).test L d0 d1 η1 ω-
      expectation _ _ (score (nativeLocalTests L d0 d1 η1 (directionIndices t.val g)
        (fun _ => indices_direction_edge t.property) .direction))) ε at receipt
    rw [native_dir_same_reservation L d0 d1 η1 t ω Ω eqR.symm,direction_stock_mean L d0 d1 η1 t.val t.property] at receipt
    change Box (score (nativeLocalTests L d0 d1 η1 (directionIndices t.val g)
      (fun _ => indices_direction_edge t.property) .direction) Ω-undirectedMass a phys) ε at receipt
    rw [←native_direction_stock L d0 d1 η1 Ω t.val t.property rfl] at receipt
    have l := L.edge_sum phys hp
    change Box (_-1) δ
    have e' : t.val.arc=directed phys (Ω (.inl phys)) := rfl
    rw [e'] at receipt
    have w := cap
    have a₁ := receipt.1
    have a₂ := receipt.2
    exact ⟨by grind,by grind⟩
  · rintro ⟨i,x⟩
    have receipt := raw (.slot (i,x))
    change Box (score (nativeLocalTests L d0 d1 η1 (slotIndices R x i) (fun _ => indices_slot_edge) .slot) ω-
      expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
       (score (nativeLocalTests L d0 d1 η1 (slotIndices R x i) (fun _ => indices_slot_edge) .slot))) ε at receipt
    rw [slot_stock_mean] at receipt
    have hi := L.slot_sum i x
    have res := nativeReserve_upper (d := d) d1
    have ur : 0<1-nativeReserve d := by grind
    have vratio : slotMass R a x i/(1-nativeReserve d)≤1 := by
      apply Rat.le_of_mul_le_mul_right _ ur
      rw [Rat.div_mul_cancel (Rat.ne_of_gt ur),Rat.one_mul]
      have b := nativeReserve_pos d0
      unfold nativeReserve at b res ⊢
      grind
    have drift := (corrected_slot_drift L d0 d1 η1 ω B i x).weaken bound
    by_cases e : reservation ω (i,x)=true
    · rw [native_slot_stock L d0 d1 η1,eqR,ite_eq_left e]
      grind
    · rw [native_slot_stock L d0 d1 η1 ω,ite_eq_right e] at drift
      have a' := drift.2
      have b' := receipt.2
      have w := cap
      grind
  · intro t req he
    obtain ⟨phys,hp,h⟩ := List.mem_map.mp he
    let task : ActualTag R := ⟨(phys,Ω (.inl phys)),hp⟩
    have h' : task.val.arc=t.edge := h
    have eq : assignmentTicket (task.val,t.guest)=t := by
      exact Ticket.eq_of_request_edge (Prod.ext (congrArg (fun e : Directed v => e.1) h') rfl) h'
    have sample := raw (.witness (task,t.guest))
    have mean := raw_witness_lower L d0 d1 η1 enough task.val task.property t.guest
    change Box (score ((witnessCandidates L d0 d1 η1 task.val t.guest).map Candidate.test) ω-
      expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
        (score ((witnessCandidates L d0 d1 η1 task.val t.guest).map Candidate.test))) ε at sample
    rw [←witness_stock_normalized L d0 d1 η1 ω task.val t.guest,eq] at sample
    have drift := (corrected_witness_drift L d0 d1 η1 ω B t).weaken bound2
    let new := nativeStock R Q allow Ω a d (fun x => supportedTicket allow (reservation ω) t (assignmentTicket x))
    let old := nativeStock R Q allow ω a d (fun x => supportedTicket allow (reservation ω) t (assignmentTicket x))
    change Box ((v:Rat)⁻¹*(new-old)) _ at drift
    have d' := drift.1
    have e' := sample.1
    have w := witnessFloor
    have low : ζ≤(v:Rat)⁻¹*new := by grind
    have h := Rat.mul_le_mul_of_nonneg_right low v0
    change _≤nativeStock R Q allow Ω a d _
    rw [eqR]
    have eq := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt vp)
    exact (by change _≤new; grind)

end BHPT.TerminalMoments
