module
public import BHPT.PathChestCutSigned

@[expose] public section

/-! The isolated vertex is not an extra demand hypothesis. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip Wire Engine

variable {b j q n m g t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {D : DBook I L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook I (D.afterGraph P) t} {J : FProgram (hostOrder b) g n}

theorem Live.special_quoted (live : Live L G) (s : Fin (hostOrder b) → Bool)
    (S : Fin t→AtomTemplate (hostOrder b) m) (Q : BulkSite (hostOrder b) m t → Rat)
    (k : Bool) : sideQuote S s G L.special Q k = 0 := by
  have empty (good : Fin 1 → Fin (hostOrder b) → Bool) :
      PathMenu.eligible G good 0 [L.special] = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mem
    obtain ⟨e,he,rel⟩ := ((PathMenu.mem_eligible G good 0 [L.special] x).mp mem).2 L.special (by simp)
    rcases rel with h|h
    · exact (live.active e he).2 h.2.symm
    · exact (live.active e he).1 h.2.symm
  simp only [sideQuote,menu,empty,scan,BulkVacancy.score,List.map_nil,List.sum_nil]

theorem special_short (L : SideLayout b) (A : List (Fin j × Fin b)) :
    endIncidence L.special (L.pendingPairs A)=0 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [endIncidence,SideLayout.pendingPairs,List.map_cons,List.sum_cons,point,
      ite_eq_right (Ne.symm (L.left_active a.2)),ite_eq_right (Ne.symm (L.right_active a.2)),
      Nat.zero_add] at ih ⊢
    exact ih

theorem special_long (L : SideLayout b) (s : Fin (hostOrder b) → Bool)
    (ends : ∀ i,(J.ends i).1≠L.special ∧ (J.ends i).2≠L.special) :
    signedJobs s L.special (requestsOf J) = 0 := by
  unfold signedJobs requestsOf
  induction List.finRange n with
  | nil => rfl
  | cons a A ih =>
    simp only [List.map_cons,List.sum_cons,signedEndpoints,Ne.symm (ends a).1,Ne.symm (ends a).2,
      or_self,ite_false,Int.zero_add] at ih ⊢
    exact ih

variable {δ : Role→Rat} {Δ η z ε κ jerr long : Rat} {side : Bool→Rat} {cross : Rat}
  (M : MenuPlan E.roster.templates 8 17 Δ)
  (legal : ∀ a∈M.T,E.roster.positionLegal a)
  (h : ∀ s,E.debit s=targetDiag D E J s)
  (total : (D.afterGraph P).edges.length=7*t+3*(j*q)+11*n)
  (live : Live L (D.afterGraph P))
  (sl : ∀ i,E.side (L.left.toFun i)=false)
  (sr : ∀ i,E.side (L.right.toFun i)=true)
  (tr : tracks L (D.afterGraph P) D.pending (afterWalls D P) (StageG.rate side cross δ) z)
  (z0 : 0≤z) (hb : 0<b) (η0 : 0≤η)
  (point : ∀ x k y,(D.afterGraph P).Adj y x → sideGood E.side x k y=true → ∀ ne : x≠y,
    Near (remain M.T M.w (physicalToken t (Edge.ofDistinct x y ne)))
      (signedFraction E x k) η)
  (original : ∀ s, Near (longDiag J E.side s:Rat) ((n:Rat)/4) ε)

include M legal h total live sl sr tr z0 hb η0 point original in
theorem e_signed_all
    (ends : ∀ i,(J.ends i).1≠L.special ∧ (J.ends i).2≠L.special)
    (short : ∀ a i,Near (endIncidence (FStock.named L a i) (L.pendingPairs D.pending):Rat)
      (((j:Rat)*q)*(b:Rat)⁻¹) κ)
    (longs : ∀ a i k,Near (requestsOn E.side (FStock.named L a i) k (requestsOf J):Rat) long jerr)
    {μ : Rat} (margin : forecastError b η z ε κ jerr≤μ) (x : Fin (hostOrder b)) :
    Box (sideQuote E.roster.templates E.side (D.afterGraph P) x (remain M.T M.w) true -
      sideQuote E.roster.templates E.side (D.afterGraph P) x (remain M.T M.w) false -
      (endIncidence x (L.pendingPairs D.pending):Rat) + (signedJobs E.side x (requestsOf J):Rat)) μ := by
  have active (a : Bool) (i : Fin b) :=
    e_signed_active M legal h total live sl sr tr z0 hb η0 point original a i (short a i) (longs a i)
  rcases L.exhaustive x with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [live.special_quoted, live.special_quoted,special_short,special_long L E.side ends]
    obtain ⟨u,v⟩ := active false ⟨0,hb⟩
    simp only [Rat.natCast_ofNat,Rat.intCast_ofNat]
    exact ⟨by grind only,by grind only⟩
  · obtain ⟨u,v⟩ := active false i
    exact ⟨Rat.le_trans (show -μ≤ -forecastError b η z ε κ jerr by grind only) u,Rat.le_trans v margin⟩
  · obtain ⟨u,v⟩ := active true i
    exact ⟨Rat.le_trans (show -μ≤ -forecastError b η z ε κ jerr by grind only) u,Rat.le_trans v margin⟩

end BHPT.PathCase.StageG
