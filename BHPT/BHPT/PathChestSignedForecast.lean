module
public import BHPT.PathChestGateRetention
public import BHPT.PathChestProbeSettled

@[expose] public section

/-! One signed E forecast from the D census. The common quantitative
rates are applied to the original side counts before taking their
difference. The signed duty is never bounded by its magnitude. -/
namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.SmallCore BHPT.Nibble Wire Engine

variable {v g t e : Nat} {S : Fin t → AtomTemplate v g}
variable {G : Graph v} {q : BulkSite v g t → Rat}

private theorem signed_sum_near {α : Type} (A : List α) (f : α→Rat) {a ξ : Rat}
    (point : ∀ x∈A,Near (f x) a ξ) :
    Near ((A.map f).sum) ((A.length:Rat)*a) ((A.length:Rat)*ξ) := by
  induction A with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Rat.natCast_ofNat,Rat.zero_mul]; exact Near.refl 0
  | cons x A ih =>
    have head := point x (by simp)
    have rest := ih (fun z h => point z (List.mem_cons_of_mem x h))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    obtain ⟨h,k⟩ := head
    obtain ⟨i,j⟩ := rest
    rw [Rat.add_mul,Rat.add_mul,Rat.one_mul,Rat.one_mul]
    exact ⟨by grind only,by grind only⟩

theorem Wire.side_quote_near (S : Fin t→AtomTemplate v g) (s : Fin v→Bool)
    (G : Graph v) (x : Fin v) (q : BulkSite v g t→Rat) (b : Bool) (a ξ : Rat)
    (point : ∀ y, G.Adj y x → sideGood s x b y=true →
      ∀ h : x≠y, Near (q (physicalToken t (Edge.ofDistinct x y h))) a ξ) :
    Near (sideQuote S s G x q b) ((amount s x b G:Rat)*a) ((amount s x b G:Rat)*ξ) := by
  let A := PathMenu.eligible G (k:=0) (fun _ => sideGood s x b) 0 [x]
  let f := fun y => ((term (rays g t [x]) y).map q).prod
  have term_near (y : Fin v) (m : y∈A) : Near (f y) a ξ := by
    obtain ⟨side,adj⟩ := (PathMenu.mem_eligible G _ 0 [x] y).mp m
    have j := adj x (by simp)
    have n := Graph.adj_ne (G.adj_symm j)
    unfold f
    rw [readFactors]
    simpa only [rays,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one,
      value,spoke,line,id_eq,dite_eq_left n] using point y j side n
  change Near (BulkVacancy.score (scan S (rays g t [x]) A) q)
    ((A.length:Rat)*a) ((A.length:Rat)*ξ)
  unfold BulkVacancy.score scan
  simp only [List.map_map,Function.comp_def]
  exact signed_sum_near A f term_near

theorem Wire.signed_debit_after_D
    (P : PaidOrdinaryAtoms S) (G : Graph v) (s : Fin v→Bool) (x : Fin v)
    (A B : List (Fin v×Fin v)) (R : Fin e→AtomTemplate v g)
    (qE : BulkSite v g e→Rat) {ΔD ξ : Rat} (ρ : Bool→Rat)
    (read : ∀ b, Read (menu S G (sideGood s x b) [x]) P q ΔD)
    (point : ∀ b y, (GraphRemainder G (P.choices.flatMap AtomChoice.edges)).Adj y x →
      sideGood s x b y=true →
      ∀ h : x≠y, Near (qE (physicalToken e (Edge.ofDistinct x y h))) (ρ b) ξ)
    (rate : ∀ b, 0≤ρ b ∧ ρ b≤1) (ξ0 : 0≤ξ) {μ budget : Rat}
    (center : Box ((ρ true)*sideQuote S s G x q true - (ρ false)*sideQuote S s G x q false
      - (endIncidence x A:Rat)+(signedJobs s x B:Rat)) μ)
    (margin : μ+2*((v:Rat)*ξ+ΔD*(v:Rat))≤budget) :
    Box (sideQuote R s (GraphRemainder G (P.choices.flatMap AtomChoice.edges)) x qE true -
      sideQuote R s (GraphRemainder G (P.choices.flatMap AtomChoice.edges)) x qE false -
      (endIncidence x A:Rat)+(signedJobs s x B:Rat)) budget := by
  let G' := GraphRemainder G (P.choices.flatMap AtomChoice.edges)
  have lim (b : Bool) : (amount s x b G':Rat) ≤ v := by
    apply Rat.natCast_le_natCast.mpr
    unfold amount PathMenu.eligible
    apply Nat.le_trans (List.length_filter_le _ _)
    simp only [List.length_finRange,Nat.le_refl]
  have near (b : Bool) : Near (sideQuote R s G' x qE b)
      (ρ b * sideQuote S s G x q b) ((v:Rat)*ξ+ΔD*(v:Rat)) := by
    have n := side_quote_near R s G' x qE b (ρ b) ξ (point b)
    have n' := n.grow (Rat.mul_le_mul_of_nonneg_right (lim b) ξ0)
    have rd := read_menu P G (sideGood s x b) [x] (read b)
    have q' : Near (amount s x b G':Rat) (sideQuote S s G x q b) (ΔD*(v:Rat)) := by
      obtain ⟨a0,a1⟩ := rd
      change -(ΔD*(v:Rat))≤(amount s x b G':Rat)-sideQuote S s G x q b at a0
      change (amount s x b G':Rat)-sideQuote S s G x q b≤ΔD*(v:Rat) at a1
      exact ⟨by grind only,by grind only⟩
    have a := q'.scale (rate b).1
    have p0 : 0≤ΔD*(v:Rat) := by
      have up := q'.up
      have dn := q'.down
      grind only
    have a' := a.grow (by
      have k := Rat.mul_le_mul_of_nonneg_right (rate b).2 p0
      rwa [Rat.one_mul] at k)
    rw [Rat.mul_comm _ (ρ b)] at n'
    exact n'.combine a'
  obtain ⟨t0,t1⟩ := near true
  obtain ⟨f0,f1⟩ := near false
  obtain ⟨l,r⟩ := center
  exact ⟨by grind only,by grind only⟩

end BHPT.PathCase.StageG
