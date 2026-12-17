module
public import BHPT.PathChestSignedForecast

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.SmallCore BHPT.Nibble Wire Engine

variable {v g t : Nat} {S : Fin t → AtomTemplate v g}

def requestsOn (s : Fin v→Bool) (x : Fin v) (k : Bool)
    (B : List (Fin v×Fin v)) :=
  B.countP fun p => decide (x=p.1 ∨ x=p.2) && ((s p.1==s p.2)==k)

theorem signedJobs_counts (s : Fin v→Bool) (x : Fin v)
    (B : List (Fin v×Fin v)) :
    signedJobs s x B=(requestsOn s x true B:Int)-(requestsOn s x false B:Int) := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    obtain ⟨a,b⟩ := p
    by_cases h : x=a ∨ x=b <;> by_cases r : s a=s b <;>
      simp [signedJobs,signedEndpoints,requestsOn,h,r] at ih ⊢ <;> omega

/-- The four unsigned inventory centers that matter to the signed
calibration. The same/opposite eleven-edge request counts share
one center; the degree centers share that common base plus the
three-edge duty on the same side only. -/
theorem signed_center_of_counts (S : Fin t→AtomTemplate v g)
    (G : Graph v) (s : Fin v→Bool) (x : Fin v) (A B : List (Fin v×Fin v))
    (qD : BulkSite v g t→Rat) (ρ : Bool→Rat) (D : Bool→Rat)
    {base extra long : Rat} {γ η κ jerr : Rat}
    (rate : ∀ side,0≤ρ side ∧ ρ side≤1)
    (measured : ∀ side, Near (sideQuote S s G x qD side) (D side) γ)
    (diag : Near (ρ true*D true) (base+extra) η)
    (cross : Near (ρ false*D false) base η)
    (short : Near (endIncidence x A:Rat) extra κ)
    (longs : ∀ a, Near (requestsOn s x a B:Rat) long jerr) :
    Box (ρ true*sideQuote S s G x qD true - ρ false*sideQuote S s G x qD false
      - (endIncidence x A:Rat)+(signedJobs s x B:Rat)) (2*(γ+η)+κ+2*jerr) := by
  have γ0 : 0≤γ := by
    have a := (measured true).up
    have b := (measured true).down
    grind only
  have transport (a : Bool) := ((measured a).scale (rate a).1).grow
    (show ρ a*γ≤γ from by
      have h := Rat.mul_le_mul_of_nonneg_right (rate a).2 γ0
      rwa [Rat.one_mul] at h)
  obtain ⟨tu,td⟩ := (transport true).combine diag
  obtain ⟨fu,fd⟩ := (transport false).combine cross
  obtain ⟨su,sd⟩ := short
  obtain ⟨lu,ld⟩ := longs true
  obtain ⟨ru,rd⟩ := longs false
  rw [signedJobs_counts,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_natCast]
  exact ⟨by grind only,by grind only⟩

/-! The actual E stock makes the cancellation quantitative: an
imbalance between the original J1 diagonal request classes creates
an explicit error, and the common 22σ₁² degree pedestal cancels. -/
section Stock

variable {b j q n m g t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {J : FProgram (hostOrder b) g n}

theorem long_diag_range (c : Bool) : 0≤longDiag J E.side c ∧ longDiag J E.side c≤(n:Int) := by
  let f := fun a : Fin (hostOrder b)×Fin (hostOrder b) => EFlip.diagonal c (E.side a.1) (E.side a.2)
  have bd (W : List (Fin (hostOrder b)×Fin (hostOrder b))) :
      0≤(W.map f).sum ∧ (W.map f).sum ≤ (W.length:Int) := by
    induction W with
    | nil => simp
    | cons a W ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have h : 0≤f a ∧ f a≤1 := by unfold f EFlip.diagonal; split <;> omega
      exact ⟨by omega, by omega⟩
  simpa only [longDiag,f,requestsOf,List.length_map,List.length_finRange] using bd (requestsOf J)


theorem owed_original (h : ∀ s,E.debit s=targetDiag D E J s)
    (s : Bool) :
    (owed E s:Int)=(j:Int)*q+3*n-longDiag J E.side s := by
  unfold owed
  rw [h s,targetDiag]
  have e : edgeDiag E.side (D.afterGraph P).edges s -
    (edgeDiag E.side (D.afterGraph P).edges s+longDiag J E.side s-((j:Int)*q+3*n)) =
      (j:Int)*q+3*n-longDiag J E.side s := by omega
  rw [e]
  have cap := (long_diag_range (E:=E) (J:=J) s).2
  exact Int.toNat_of_nonneg (by have hq : 0≤(j:Int)*q := Int.mul_nonneg (by omega) (by omega); omega)

theorem signed_degree_stock
    (h : ∀ s,E.debit s=targetDiag D E J s)
    (total : (D.afterGraph P).edges.length = 7*t+3*(j*q)+11*n)
    (s : Bool) :
    2*(owed E s:Int)-(transverse E:Int) =
      (j:Int)*q+n-3*longDiag J E.side s-longDiag J E.side (!s) := by
  have h0 := owed_original (D:=D) (E:=E) (J:=J) h false
  have h1 := owed_original (D:=D) (E:=E) (J:=J) h true
  have a := (long_diag_range (E:=E) (J:=J) false).1
  have z := (long_diag_range (E:=E) (J:=J) true).1
  have cap : owed E false + owed E true ≤ (D.afterGraph P).edges.length - 7*t := by
    have hsum : (owed E false:Int)+(owed E true:Int) ≤ ((3*(j*q)+11*n:Nat):Int) := by
      simp only [Int.natCast_add,Int.natCast_mul]
      omega
    rw [total]
    omega
  have one : 7*t ≤ (D.afterGraph P).edges.length := by omega
  unfold transverse
  rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega), Int.ofNat_sub one, total]
  simp only [Int.natCast_add,Int.natCast_mul]
  cases s <;> simp only [Bool.not_false,Bool.not_true] <;> omega

/-- The diagonal budget and exact 7-edge spend close the reference
degree gap. Only the two original J1 diagonal-count deviations
contribute beyond the short-anchor average. -/
theorem signed_degree_center
    (h : ∀ s,E.debit s=targetDiag D E J s)
    (total : (D.afterGraph P).edges.length = 7*t+3*(j*q)+11*n)
    {ε : Rat}
    (long : ∀ s, Near (longDiag J E.side s:Rat) ((n:Rat)/4) ε)
    (s : Bool) :
    Near ((2*(owed E s:Rat)-(transverse E:Rat))*(b:Rat)⁻¹)
      (((j:Rat)*q)*(b:Rat)⁻¹) ((4*ε)*(b:Rat)⁻¹) := by
  have w := congrArg (fun k : Int => (k:Rat))
    (signed_degree_stock (D:=D) (E:=E) (J:=J) h total s)
  simp only [Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast] at w
  obtain ⟨a0,a1⟩ := long s
  obtain ⟨b0,b1⟩ := long (!s)
  have cent : Near (2*(owed E s:Rat)-(transverse E:Rat)) ((j:Rat)*q) (4*ε) := by
    have n4 : 4*((n:Rat)/4)=(n:Rat) := by
      rw [Rat.mul_comm,Rat.div_mul_cancel (by decide : (4:Rat)≠0)]
    have w' : 2*(owed E s:Rat)-(transverse E:Rat)=
        (j:Rat)*q+(n:Rat)-3*(longDiag J E.side s:Rat)-(longDiag J E.side (!s):Rat) := by
      exact w
    rw [w']
    exact ⟨by grind only,by grind only⟩
  have bn : 0≤(b:Rat)⁻¹ := by
    by_cases h : 0 < (b:Rat)
    · exact Rat.le_of_lt (Rat.inv_pos.mpr h)
    · have p : (b:Rat)=0 := by have := Rat.natCast_nonneg (a:=b); grind
      simp [p]
  have z := cent.scale bn
  simpa only [Rat.mul_comm] using z
/-- Combine the checked physical-block identity with the actual
guest duties. In this form a signed center is a conclusion, not
another test that the D→E caller has to establish separately. -/
theorem signed_center_from_E_stock
    {qD : BulkSite (hostOrder b) m (DBook.keys j q).length→Rat}
    (h : ∀ s,E.debit s=targetDiag D E J s)
    (total : (D.afterGraph P).edges.length = 7*t+3*(j*q)+11*n)
    (x : Fin (hostOrder b)) (ρ Dcenter : Bool→Rat)
    {γ η κ jerr ε long : Rat}
    (rate : ∀ side,0≤ρ side ∧ ρ side≤1)
    (measured : ∀ side, Near (sideQuote D.roster.templates E.side G x qD side) (Dcenter side) γ)
    (diag : Near (ρ true*Dcenter true) (2*(owed E (E.side x):Rat)*(b:Rat)⁻¹) η)
    (cross : Near (ρ false*Dcenter false) ((transverse E:Rat)*(b:Rat)⁻¹) η)
    (short : Near (endIncidence x (L.pendingPairs D.pending):Rat)
      (((j:Rat)*q)*(b:Rat)⁻¹) κ)
    (longs : ∀ a, Near (requestsOn E.side x a (requestsOf J):Rat) long jerr)
    (original : ∀ side, Near (longDiag J E.side side:Rat) ((n:Rat)/4) ε) :
    Box (ρ true*sideQuote D.roster.templates E.side G x qD true -
      ρ false*sideQuote D.roster.templates E.side G x qD false -
      (endIncidence x (L.pendingPairs D.pending):Rat)+(signedJobs E.side x (requestsOf J):Rat))
      (2*(γ+η+(4*ε)*(b:Rat)⁻¹)+κ+2*jerr) := by
  have step := signed_degree_center (D:=D) (E:=E) (J:=J) h total original (E.side x)
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul] at step
  let e := (4*ε)*(b:Rat)⁻¹
  let T := (transverse E:Rat)*(b:Rat)⁻¹
  let A' := ((j:Rat)*q)*(b:Rat)⁻¹
  have e0 : 0≤e := by
    have a := step.up
    have b' := step.down
    unfold e
    grind only
  have fit : Near (2*(owed E (E.side x):Rat)*(b:Rat)⁻¹) (T+A') e := by
    obtain ⟨a,b'⟩ := step
    dsimp [T,A',e]
    exact ⟨by grind only,by grind only⟩
  have z := signed_center_of_counts (η:=η+e) D.roster.templates G E.side x (L.pendingPairs D.pending)
    (requestsOf J) qD ρ Dcenter rate measured (diag.combine fit)
    (cross.grow (by grind only)) short longs
  simpa only [e,Rat.add_assoc] using z

end Stock

end BHPT.PathCase.StageG
