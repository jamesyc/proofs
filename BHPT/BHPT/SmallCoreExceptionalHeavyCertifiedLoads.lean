module
public import BHPT.SmallCoreExceptionalHeavyNativeGuard

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family k} (A : Z.HeavyDateRoster trees)
variable {C : Fin 3→List (Fin (m+1+p))} {Q W : List (Fin (m+1+p))}
variable {size a μ : Nat} {aux : Fin k→List (Fin (m+1+p)×Nat)} {ix : List (Fin k)}

theorem paid_outside_zero {L : List (Move N)} {M : List ScheduledWeight} {floor : Nat}
    (native : PaidByCell C floor L M) (x : Fin N) (away : ∀ c,x∉C c)
    (S : Fin N→Nat) :
    final S L x=S x := by
  induction native generalizing S with
  | nil => rfl
  | @cons e t L M w hm menu size nd more ih =>
    have off : x≠e.host := fun he=>away t.1 (he ▸ hm)
    change final (update S e) L x=S x
    rw [ih,update,ite_eq_right off,Nat.add_zero]

theorem stored_heavy_bounds (Gm : HeavyInitialGeometry Z A size Q W C a μ aux ix)
    {left : List (Fin k)} {world : Z.HeavyWorld k}
    (P : ActualHeavyDateState Z A size C (schedule Z A ix) aux left world) :
    (∀ x,world.loads x≤10031*size) ∧
    (∀ x,10000*((pairBlockedGuests world.pairs x).length*(10009*size))≤size*size) := by
  classical
  have upper (x : Fin N) : world.loads x≤10031*size := by
    by_cases has : ∃ c,x∈C c
    · obtain ⟨c,xc⟩ := has
      have depth := P.accounting.prefix_upper Gm.big Gm.mean Gm.cellND Gm.separate Gm.jump Gm.funds x c xc
      have mean := Gm.mean
      omega
    · have exact := P.accounting.loads
      rw [←exact,paid_outside_zero P.accounting.genuine x (fun c h=>has ⟨c,h⟩)]
      exact Nat.zero_le _
  have rr (i : Fin k) :
      mass (world.pairs.atGuest i) (P.auxBook.weights.actual i)≤(a+10031)*size :=
    P.auxBook.row_cap i a 10031 (Gm.auxRow i) (Nat.le_trans (P.chosenSize i) (Nat.mul_le_mul_right _ (by decide)))
  have cc (x : Fin N) :
      mass (guestAt world.pairs x) (fun i=>P.auxBook.weights.actual i x)≤(a+10031)*size :=
    P.auxBook.col_cap x a 10031 (Gm.auxCol x) (upper x)
  have cube := heavy_ready_prefix_numeric world.pairs P.auxBook.weights.actual Gm.cutoff
    (by have := Gm.big;omega) (fun _ _ h=>P.auxBook.weights.heavy_actual h) rr cc
  refine ⟨upper,fun x=>?_⟩
  have lo : (pairBlockedGuests world.pairs x).length*10009≤(pairBlockedGuests world.pairs x).length*(a+10031) :=
    Nat.mul_le_mul_left _ (by omega)
  have steps := Nat.le_trans (Nat.mul_le_mul_left 10000 lo) (cube.2 x)
  have factor := Nat.mul_le_mul_right size steps
  simpa only [Nat.mul_assoc] using factor

theorem certified_terminal_loads (Gm : HeavyInitialGeometry Z A size Q W C a μ aux ix)
    {start stop : Z.HeavyWorld k}
    (run : TracedRun Z A C Q W (size*333/1000) ix start stop)
    (P : ActualHeavyDateState Z A size C (schedule Z A ix) aux [] stop)
    (zero : start.loads=fun _=>0) (unique : ix.Nodup)
    (small : ∀ c,(C c).length≤size/3+1)
    (low : ∀ c,size*μ≤3*cellCharge c (schedule Z A ix)+27*size)
    (prefixCredit : ∀ y∈W,forestLoad (TracedRun.originalRootedPrefix Z A C W ix) y≤forestLoad start.meter.selectedChildren y)
    (finalReverse : ∀ x∈Q,10000000000*(targetsInto (Z.internalDebits++stop.paid) W x).length≤size) :
    ∀ c x,x∈C c→μ-10*size≤stop.loads x ∧ stop.loads x≤μ+22*size := by
  intro c x xc
  have roots (i : Fin k) (im : i∈ix) : mass (jobs Z A C i).originalSelected (tipCount (trees i))≤10009*size := by
    have eq := ((A.date i).sampled_todo.map (tipCount (trees i))).sum_nat
    change (((sampled (A.date i).todo).map (tipCount (trees i))).sum)≤_
    rw [eq]
    exact Gm.selectedMass i im
  have pairCap := (stored_heavy_bounds Z A Gm P).2 x
  have miss := TracedRun.fixed_head_omission_triangle Z run c x xc Gm.separate unique roots
    prefixCredit P.wholeDonor pairCap (finalReverse x (Gm.cellQ c xc))
  exact ⟨TracedRun.terminal_heavy_floor Z run c x xc zero Gm.big Gm.mean Gm.cellND Gm.separate
      (small c) Gm.jump (low c) miss,
    P.accounting.prefix_upper Gm.big Gm.mean Gm.cellND Gm.separate Gm.jump Gm.funds x c xc⟩

namespace TracedRun
variable {A : Z.HeavyDateRoster trees} {floor : Nat} {I : List (Fin k)} {start stop : Z.HeavyWorld k}

noncomputable def selected_issued :
    {I : List (Fin k)}→{start stop : Z.HeavyWorld k}→TracedRun Z A C Q W floor I start stop →
    (Fin k→List (Fin N×Nat))→Fin k→List (Fin N×Nat)
  | _,_,_,.done _,P => P
  | i::_,_,_,.add _ row tail,P =>
    let paid := (row.paid.bill.map (fun e=>(e.host,e.weight))).reverse
    selected_issued tail (fun j=>if j=i then paid++P j else P j)

theorem selected_issued_exact (run : TracedRun Z A C Q W floor I start stop)
    (P : Fin k→List (Fin N×Nat))
    (fits : ∀ i,(P i).map Prod.fst=start.pairs.selected i) :
    ∀ i,((run.selected_issued Z P) i).map Prod.fst=stop.pairs.selected i := by
  induction run generalizing P with
  | done => exact fits
  | @add i rest start stop ban row tail ih =>
    change ∀ j,((tail.selected_issued Z (fun j=>if j=i then (row.paid.bill.map (fun e=>(e.host,e.weight))).reverse++P j else P j)) j).map Prod.fst=_
    apply ih
    intro j
    by_cases h : j=i
    · subst j
      simp only [List.map_append, List.map_reverse,List.map_map,Function.comp_def,ite_true]
      rw [fits,row.paid.selectedI,row.paid.readback]
    · simp only [ite_eq_right h,fits,(row.paid.rest j h).2]

theorem selected_issued_small (run : TracedRun Z A C Q W floor I start stop)
    (P : Fin k→List (Fin N×Nat)) (price : Nat)
    (init : ∀ i x,x∈P i→x.2≤price)
    (budget : ∀ t∈schedule Z A I,t.2≤price) :
    ∀ i u,u∈run.selected_issued Z P i→u.2≤price := by
  induction run generalizing P with
  | done => exact init
  | @add i rest start stop ban row tail ih =>
    change ∀ j u,u∈tail.selected_issued Z (fun j=>if j=i then
      (row.paid.bill.map (fun e=>(e.host,e.weight))).reverse++P j else P j) j→u.2≤price
    apply ih _ _ (fun u hm=>budget u (List.mem_append_right _ hm))
    intro j u
    by_cases same : j=i
    · subst j
      simp only [ite_true,List.mem_append,List.mem_reverse,List.mem_map]
      rintro (⟨e,em,rfl⟩|prior)
      · have rowSchedule := tagged_from_original (A.kind i) (tipCount (trees i))
          row.paid.framed row.paid.charged (legal_chosen row.paid.greedy)
        exact rowSchedule.jumps (fun t h=>budget t (List.mem_append_left _ h)) e em
      · exact init i u prior
    · simpa only [ite_eq_right same] using init j u

theorem selected_last_sublist (run : TracedRun Z A C Q W floor I start stop)
    (begin : ∀ i,(start.pairs.selected i).Sublist (start.pairs.atGuest i)) :
    ∀ i,(stop.pairs.selected i).Sublist (stop.pairs.atGuest i) := by
  induction run with
  | done => exact begin
  | @add i rest start stop ban row tail ih =>
    apply ih
    intro j
    by_cases e : j=i
    · subst j
      change (row.paid.nextBook.selected i).Sublist (row.paid.nextBook.atGuest i)
      rw [row.paid.selectedI,row.paid.atI]
      exact (begin i).append_left _
    · change (row.paid.nextBook.selected j).Sublist (row.paid.nextBook.atGuest j)
      rw [(row.paid.rest j e).1,(row.paid.rest j e).2]
      exact begin j

theorem selected_heavy_overlap (run : TracedRun Z A C Q W floor I start stop)
    (P : Fin k→List (Fin N×Nat)) (fit : ∀ i,(P i).map Prod.fst=start.pairs.selected i)
    (begin : ∀ i,(start.pairs.selected i).Sublist (start.pairs.atGuest i))
    (init : ∀ i y,y∈P i→y.2≤9*size)
    (budget : ∀ t∈schedule Z A I,t.2≤9*size) {x y : Fin N} (ne : x≠y) :
    Series (fun i=>if x∈stop.pairs.selected i ∧ y∈stop.pairs.atGuest i then
      forestLoad (run.selected_issued Z P i) x else 0)≤9*size := by
  apply stop.pairs.one_selected_overlap _ (9*size) _ ne
  intro i q _
  let L := run.selected_issued Z P i
  have nodup : (L.map Prod.fst).Nodup := by
    rw [run.selected_issued_exact Z P fit]
    exact (run.selected_last_sublist Z begin i).nodup (stop.pairs.siteDistinct i)
  have cap := run.selected_issued_small Z P _ init budget i
  have small (L : List (Fin N×Nat)) (nodup : (L.map Prod.fst).Nodup)
      (cap : ∀ u∈L,u.2≤9*size) : forestLoad L q≤9*size := by
    induction L with
    | nil => exact Nat.zero_le _
    | cons u us ih =>
      have nd := List.nodup_cons.mp nodup
      change (if u.1=q then u.2 else 0)+forestLoad us q≤_
      by_cases eq : u.1=q
      · have empty : forestLoad us q=0 := by
          have cover : ∀ r∈us,r.1≠q := fun r h e=>nd.1 (List.mem_map.mpr ⟨r,h,e.trans eq.symm⟩)
          unfold forestLoad mass
          rw [List.map_congr_left (g:=fun _=>0) (fun r h=>ite_eq_right (cover r h))]
          exact (mass_const us 0).trans (Nat.zero_mul _)
        rw [ite_eq_left eq,empty,Nat.add_zero]
        exact cap u List.mem_cons_self
      · rw [ite_eq_right eq,Nat.zero_add]
        exact ih nd.2 (fun r hm=>cap r (List.mem_cons_of_mem _ hm))
  exact small L nodup cap

end TracedRun
end BHPT.SmallCore.Regular.Layout.HeavyDateRoster
