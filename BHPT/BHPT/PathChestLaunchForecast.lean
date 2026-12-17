module
public import BHPT.PathChestLaunchMenu

@[expose] public section

/-! A bridge across the actual D payment. The only observations
used after D are part of its single, fixed test catalogue. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip Wire Engine

variable {b j q n m g t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {S : Sweep I}
  {D : DBook I L S.remainder j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {Y : EBook I S.remainder t} {E : EBook I (D.afterGraph P) t}
  {J : FProgram (hostOrder b) g n} {V : LongRows J I}

theorem Census.relax {δ : Role→Rat} {u z : Rat} {A : List (Fin j×Fin b)}
    {W : Fin j→List (Fin (hostOrder b))}
    (h : Census L A W δ u) (budget : u≤z) : Census L A W δ z :=
  ⟨fun x => (h.duties x).grow budget,
   fun v => (h.triple v).grow budget,
   fun v x a c d => (h.four v x a c d).grow budget,
   fun v => (h.two v).grow budget,
   fun v w a c d e => (h.disjoint v w a c d e).grow budget⟩

structure EScale.Accuracy (s : EScale b j q n m t) (r : Nat) (u z' : Rat) : Prop where
  census : 0≤u ∧ u≤z'
  signed : forecastError b s.η s.z s.ε (u+u) s.jerr≤((4*r:Nat)-2*s.Δ*(hostOrder b:Rat))
  panels : (b:Rat)*(8*s.η)+s.z+8*(s.z+1) ≤ z'-s.Δ*(hostOrder b:Rat)

variable {s : EScale b j q n m t} (ok : s.Permitted)
  (h : LaunchInventory S D Y V) (start : BudgetB I) (clean : Sweep.exclusive L I S.W)
  (guests : m≤2*hostOrder b)
  (anchor : ∀ a, Near (anchorTotal Y a:Rat) (t:Rat) s.γ)
  (long : ∀ a, Near (longDiag J Y.side a:Rat) ((n:Rat)/4) s.ε)
  (scatter : scatteredEnds Y s.scatter)
  {δ : Role→Rat}
  (tr : tracks L (D.afterGraph P) D.pending (afterWalls D P)
    (StageG.rate (fun _ => s.d) s.d δ) s.z)
  {price : BulkSite (hostOrder b) m (DBook.keys j q).length→Rat}
  (old : PoolScores Y S.remainder D.roster.templates price s.w s.d s.l s.h s.ΔD)
  (read : ∀ a c (Z : List (Fin (hostOrder b))), Z.Nodup → Z.length≤2 →
    Read (menu D.roster.templates S.remainder (roleGate Y.free Y.side a c) Z) P price s.ΔD)
  (cells : QuasiCells (peelBook Y (D.paidEdges P)) s.d s.Q)

variable (clive : Live L S.remainder)

include ok h start clive guests anchor long scatter tr old read cells in
theorem forecast_from_D_live {H l r : Nat} {u z' : Rat}
    (budget : s.Accuracy r u z') (hb : 1<b) (du : ∀ a,0≤δ a ∧ δ a≤1)
    (census : Census L D.pending (afterWalls D P) δ u)
    (stars : ∀ a i k,Near (requestsOn Y.side (FStock.named L a i) k (requestsOf J):Rat)
      s.long s.jerr)
    (band : RateBand S.remainder price s.α s.β)
    (support : FSupport L S.remainder J Y.side H l s.Δ s.ΔD s.α s.τ)
    (held : ∀ W∈frequencyTests D.roster.templates J Y.side S.remainder,Read W P price s.ΔD) :
    ∃ E : EBook I (D.afterGraph P) t, ∃ M : MenuPlan E.roster.templates 8 17 s.Δ,
      S.distributed D E V ∧ Segregated S D E V ∧ TaskRegister D E J ∧
      (∀ a,E.debit a=targetDiag D E J a) ∧ (∀ a∈M.T,E.roster.positionLegal a) ∧
      EForecast E L J D.pending (afterWalls D P) (remain M.T M.w) δ z' s.Δ H l r := by
  obtain ⟨E,M,o,side,free,target,orig,level,point⟩ :=
    select_from_D_live ok h start guests anchor long scatter tr old read cells clive
  obtain ⟨names,sep,reg⟩ := h.transfer o side free
  have total := (h.stock P start).1
  have live : Live L (D.afterGraph P) :=
    clive.inherit_sub (fun _ e => (Hall.mem_without.mp e).1)
  have unit : 0≤s.d ∧ s.d≤1 := ⟨Rat.le_of_lt ok.rates.d0,ok.d1⟩
  have legal := orig.legal E M
  refine ⟨E,M,names,sep,reg,target,legal,?_⟩
  apply native_forecast (ΔD:=s.ΔD) (jerr:=s.jerr) (long:=s.long) (ε:=s.ε)
    M legal target total live reg.sl reg.sr tr ok.z0 hb ok.η0 point _ census
    budget.census.1 reg.ends _ budget.signed band _ _ du (fun _ => unit) unit budget.panels
  all_goals rw [side]
  all_goals first | exact long | exact stars | exact held | rw [level]; exact support

include ok h start clean guests anchor long scatter tr old read cells in
theorem forecast_from_D {H l r : Nat} {u z' : Rat}
    (budget : s.Accuracy r u z') (hb : 1<b) (du : ∀ a,0≤δ a ∧ δ a≤1)
    (census : Census L D.pending (afterWalls D P) δ u)
    (stars : ∀ a i k,Near (requestsOn Y.side (FStock.named L a i) k (requestsOf J):Rat)
      s.long s.jerr)
    (band : RateBand S.remainder price s.α s.β)
    (support : FSupport L S.remainder J Y.side H l s.Δ s.ΔD s.α s.τ)
    (held : ∀ W∈frequencyTests D.roster.templates J Y.side S.remainder,Read W P price s.ΔD) :
    ∃ E : EBook I (D.afterGraph P) t, ∃ M : MenuPlan E.roster.templates 8 17 s.Δ,
      S.distributed D E V ∧ Segregated S D E V ∧ TaskRegister D E J ∧
      (∀ a,E.debit a=targetDiag D E J a) ∧ (∀ a∈M.T,E.roster.positionLegal a) ∧
      EForecast E L J D.pending (afterWalls D P) (remain M.T M.w) δ z' s.Δ H l r :=
  forecast_from_D_live ok h start guests anchor long scatter tr old read cells (S.clean clean) budget hb du census stars band support held

end BHPT.PathCase.StageG
