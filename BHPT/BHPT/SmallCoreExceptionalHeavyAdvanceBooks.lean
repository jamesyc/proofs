module
public import BHPT.SmallCoreExceptionalHeavyClosedReady

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted RegularGreedy
variable {w g : Nat}

theorem exact_mapped_bill {α : Type} (L : List (Move w)) (src : List α)
    (image : α→Fin w) (rate : α→Nat)
    (labels : src.map image=L.map Move.host)
    (weights : L.map Move.weight=src.map rate) :
    L.map (fun e=>(e.host,e.weight))=src.map (fun u=>(image u,rate u)) := by
  induction L generalizing src with
  | nil => cases src <;> simp_all
  | cons e L ih =>
    cases src with
    | nil => simp at labels
    | cons u src =>
      obtain ⟨a,b⟩ := List.cons.inj labels
      obtain ⟨c,d⟩ := List.cons.inj weights
      simp only [List.map_cons,List.cons.injEq]
      exact ⟨by rw [a,c],ih src b d⟩

theorem final_bill_sum (L : List (Move w)) (S : Fin w→Nat) (x : Fin w) :
    final S L x=S x+forestLoad (L.map (fun e=>(e.host,e.weight))) x := by
  induction L generalizing S with
  | nil => simp [final,forestLoad,mass]
  | cons e L ih =>
    change final (update S e) L x=_
    rw [ih]
    simp only [update,forestLoad,mass,List.map_cons,List.sum_cons]
    by_cases h : x=e.host
    · simp [h,Nat.add_assoc]
    · simp [h,Ne.symm h]

theorem forestLoad_reverse (L : List (Fin w×Nat)) (x : Fin w) :
    forestLoad L.reverse x=forestLoad L x :=
  ((List.reverse_perm L).map (fun (r : Fin w×Nat)=>if r.1=x then r.2 else 0)).sum_nat

namespace WeightedHeavyPrefix
variable {m : Nat} {B B' : HeavyPairBook g (Fin w)}
  {aux : Fin g→List (Fin w×Nat)} {S : Fin w→Nat}

noncomputable def settle {α : Type} (P : WeightedHeavyPrefix B m aux S)
    (i : Fin g) (L : List (Move w)) (src : List α) (image : α→Fin w) (rate : α→Nat)
    (read : src.map image=L.map Move.host) (weight : L.map Move.weight=src.map rate)
    (heavy : ∀ u∈src,largeSite m (rate u)=true)
    (book : B'.atGuest i=(src.map image).reverse++B.atGuest i)
    (selected : B'.selected i=(src.map image).reverse++B.selected i)
    (others : ∀ j,j≠i→B'.atGuest j=B.atGuest j ∧ B'.selected j=B.selected j) :
    WeightedHeavyPrefix B' m aux (final S L) := by
  let pay := (src.map (fun u=>(image u,rate u))).reverse
  let paid := fun j=>if j=i then pay++P.paid i else P.paid j
  have b : pay.map Prod.fst=(src.map image).reverse := by
    simp only [pay,List.map_reverse,List.map_map,Function.comp_def]
  have rows : ∀ j,((paid j++aux j).map Prod.fst)=B'.atGuest j := by
    intro j
    by_cases h : j=i
    · subst j
      simp only [paid,ite_true,List.append_assoc,List.map_append]
      rw [b,book,←P.weights.exact,P.rowEq,List.map_append]
    · simp only [paid,ite_eq_right h]
      rw [←P.rowEq,P.weights.exact,(others j h).1]
  have rowClass : ∀ j t,t∈paid j++aux j→largeSite m t.2=true := by
    intro j t tm
    by_cases h : j=i
    · subst j
      simp only [paid,ite_true,List.append_assoc] at tm
      rcases List.mem_append.mp tm with add|old
      · have ar := List.mem_reverse.mp add
        obtain ⟨u,um,rfl⟩ := List.mem_map.mp ar
        exact heavy u um
      · exact P.weights.heavy i t (P.rowEq i ▸ old)
    · simp only [paid,ite_eq_right h] at tm
      exact P.weights.heavy j t (P.rowEq j ▸ tm)
  refine ⟨⟨(fun j=>paid j++aux j),rows,rowClass⟩,paid,(fun _=>rfl),?_,?_⟩
  · intro j
    by_cases h : j=i
    · subst j; simp only [paid,ite_true,List.map_append,b,P.selectedEq,selected]
    · simp only [paid,ite_eq_right h,P.selectedEq,(others j h).2]
  · intro x
    let inc : Fin g→Nat := fun j=>if i=j then forestLoad pay x else 0
    have eq : (fun j=>forestLoad (paid j) x)=(fun j=>forestLoad (P.paid j) x+inc j) := by
      funext j
      by_cases h : j=i
      · subst j
        simp only [paid,inc,ite_true,forestLoad,mass_append_exact,Nat.add_comm]
      · simp [paid,inc,h,Ne.symm h]
    rw [eq,series_add,series_point i,←P.loadEq,final_bill_sum,exact_mapped_bill L src image rate read weight]
    rw [forestLoad_reverse]

end WeightedHeavyPrefix

theorem tagged_from_original {T : Tree}
    {C : Fin 3→List (Fin w)} {floor : Nat} {L : List (Move w)}
    {xs : List (Fin T.order)} (kind : Fin T.order→Fin 3) (rate : Fin T.order→Nat)
    (bound : HeavyCellMatch (fun u=>C (kind u)) floor L xs)
    (weight : L.map Move.weight=xs.map rate)
    (valid : ∀ e∈L,e.host∈e.allowed) :
    PaidByCell C floor L (xs.map (fun u=>(kind u,rate u))) := by
  induction bound with
  | nil => exact .nil
  | @cons e x L xs p _ ih =>
    obtain ⟨r,s⟩ := List.cons.inj weight
    exact .cons r (p.1 (valid e List.mem_cons_self)) p.1 p.2.1 p.2.2
      (ih s (fun _ h=>valid _ (List.mem_cons_of_mem _ h)))


private theorem legal_append {S : Fin w→Nat} {L K : List (Move w)}
    (p : Legal S L) (q : Legal (final S L) K) : Legal S (L++K) := by
  induction p with
  | done => exact q
  | step S e L hit min _ ih =>
    exact .step S e (L++K) hit min (ih q)

private theorem paid_append {C : Fin 3→List (Fin w)} {floor : Nat}
    {L K : List (Move w)} {s t : List ScheduledWeight}
    (a : PaidByCell C floor L s) (b : PaidByCell C floor K t) :
    PaidByCell C floor (L++K) (s++t) := by
  induction a with
  | nil => exact b
  | cons w h m p n _ ih => exact .cons w h m p n ih

def ActualHeavyProgress.advance {C : Fin 3→List (Fin w)} {floor : Nat} {S : Fin w→Nat}
    {plan current later : List ScheduledWeight} (P : ActualHeavyProgress C floor plan (current++later) S)
    (L : List (Move w)) (leg : Legal S L) (seen : PaidByCell C floor L current) :
    ActualHeavyProgress C floor plan later (final S L) where
  placed := P.placed++L
  paid := P.paid++current
  genuine := paid_append P.genuine seen
  exact := by rw [List.append_assoc]; exact P.exact
  legal := legal_append P.legal (P.loads.symm ▸ leg)
  loads := by rw [final_append,P.loads]

end BHPT.SmallCore.ExceptionalSelected

namespace BHPT.SmallCore.Regular.Layout.HeavyDatedJob.Receipt
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {J : Z.HeavyDatedJob T}
variable {E : List (Edge (m+1+p))} {Q W qBan wBan : List (Fin (m+1+p))}
variable {i : Fin k} {B : HeavyPairBook k (Fin (m+1+p))} {S : Fin (m+1+p)→Nat}
  {floor m₀ : Nat} {aux : Fin k→List (Fin (m+1+p)×Nat)}
variable (rct : Receipt Z J E Q W qBan wBan i B S floor)

noncomputable def carryWeights (P : WeightedHeavyPrefix B m₀ aux S)
    (heavy : ∀ u∈J.originalSelected,largeSite m₀ (tipCount T u)=true) :
    WeightedHeavyPrefix rct.nextBook m₀ aux (final S rct.bill) :=
  P.settle i rct.bill J.originalSelected rct.placement.image (tipCount T)
    rct.readback rct.charged heavy rct.atI rct.selectedI rct.rest

noncomputable def carryProgress {plan later : List ScheduledWeight} {C : Fin 3→List (Fin (m+1+p))}
    (kind : Fin T.order→Fin 3) (chart : J.cell=(fun u=>C (kind u)))
    (P : ActualHeavyProgress C floor plan
      ((J.originalSelected.map (fun u=>(kind u,tipCount T u)))++later) S) :
    ActualHeavyProgress C floor plan later (final S rct.bill) :=
  P.advance rct.bill rct.greedy
    (tagged_from_original kind (tipCount T) (chart ▸ rct.framed) rct.charged (legal_chosen rct.greedy))

end BHPT.SmallCore.Regular.Layout.HeavyDatedJob.Receipt
