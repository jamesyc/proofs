module
public import BHPT.BinaryTerminalTests
public import BHPT.NibbleUniformMatching

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {α : Type}

/-- The canonical support of a product test. For singleton tests below
this is the injective list of its actual observation addresses. -/
def testSites (T : ProductTest v m) : List (Fin v) :=
  T.flatMap (List.map Factor.site)

def singletonTest (L : List α) (f : α→Factor v m) : ProductTest v m :=
  L.map (fun x => [f x])

theorem singletonSites (L : List α) (f : α→Factor v m) :
    testSites (singletonTest L f)=L.map (fun x => (f x).site) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [testSites,singletonTest,List.map_cons,List.flatMap_cons,List.map_nil,
      List.cons_append,List.nil_append] at ih ⊢
    rw [ih]

theorem singletonTests_degree (L : List α) (f : α→Factor v m)
    (nd : (testSites (singletonTest L f)).Nodup) (x : Fin v) :
    count (singletonTest L f) (fun t => hasSite t x)≤1 := by
  rw [singletonSites] at nd
  have nd' : ((L.map (fun a => (f a).site)).filter fun y => decide (y=x)).Nodup := nd.filter _
  have h := nd'.length_le_of_subset
    (l₂ := [x]) (fun {y} hy => by
      have eq : y=x := of_decide_eq_true (List.mem_filter.mp hy).2
      simp [eq])
  unfold count singletonTest
  rw [List.filter_map,List.length_map]
  rw [List.filter_map,List.length_map] at h
  simpa only [hasSite,Function.comp_def,List.any_cons,List.any_nil,Bool.or_false,List.length_cons,List.length_nil,Nat.zero_add] using h

theorem initialise_boxed (G : Hypergraph v m) (a : Fin m→Rat) (f : Factor v m)
    (a0 : ∀ e,0≤a e) (cap : ∀ x,rowStock (initial G) x a≤1)
    (base : Box f.base 1) (vals : ∀ e,Box (f.value e) 1) :
    (initialiseFactor G a f).Boxed 1 :=
  ⟨base,observation_convex G a f 1 base vals a0 (cap f.site),vals⟩

theorem vacancy_initialized_box (G : Hypergraph v m) (a : Fin m→Rat)
    (a0 : ∀ e,0≤a e) (cap : ∀ x,rowStock (initial G) x a≤1) (x : Fin v) :
    (initialiseFactor G a (vacancyFactor x)).Boxed 1 :=
  initialise_boxed G a _ a0 cap (⟨by decide,by decide⟩ : Box 1 1) (fun _ => (⟨by decide,by decide⟩ : Box 0 1))

theorem witness_initialized_box (G : Hypergraph v m) (a : Fin m→Rat)
    (a0 : ∀ e,0≤a e) (cap : ∀ x,rowStock (initial G) x a≤1) (x : Fin v) (k : Fin m→Bool) :
    (initialiseFactor G a (witnessFactor x k)).Boxed 1 :=
  initialise_boxed G a _ a0 cap (⟨by decide,by decide⟩ : Box 0 1) (fun e => by
    change Box (indicator (k e)) 1
    cases k e <;> exact ⟨by decide,by decide⟩)

end BHPT.Nibble

namespace BHPT.Binary

open Nibble
variable {v g : Nat}
variable (T : List (Ticket v g)) (Q : List (Request v g)) (A : List (Directed v))
variable (allow reserve : Fin g×Fin v→Bool) (a : Fin T.length→Rat)

/-- Every terminal statistic is a sum of singleton factors, with a
distinct resource address for each summand. -/
theorem terminal_singleton (qND : Q.Nodup) (aND : A.Nodup)
    (a0 : ∀ e,0≤a e) (cap : ∀ x,rowStock (initial (ticketHypergraph T)) x a≤1)
    (j : TerminalLabel v g) :
    ∃ (α : Type) (L : List α) (f : α→Factor (ResourceCount v g) T.length),
      initializedTicketTest T Q A allow reserve a j=singletonTest L f ∧
      (testSites (singletonTest L f)).Nodup ∧
      (∀ x,f x=(initialiseFactor (ticketHypergraph T) a (f x))) ∧
      (∀ x,(f x).Boxed 1) := by
  have assemble {α : Type} (L : List α) (key : α→Fin (ResourceCount v g))
      (f : Fin (ResourceCount v g)→Factor (ResourceCount v g) T.length)
      (nd : L.Nodup) (inj : ∀ {x y},x∈L→y∈L→key x=key y→x=y)
      (site : ∀ x,(f x).site=x) (boxed : ∀ x,(initialiseFactor (ticketHypergraph T) a (f x)).Boxed 1)
      (shape : ticketTest T Q A allow reserve j=singletonTest L (f ∘ key)) :
      ∃ (α : Type) (L : List α) (f : α→Factor (ResourceCount v g) T.length),
        initializedTicketTest T Q A allow reserve a j=singletonTest L f ∧
        (testSites (singletonTest L f)).Nodup ∧
        (∀ x,f x=(initialiseFactor (ticketHypergraph T) a (f x))) ∧
        (∀ x,(f x).Boxed 1) := by
    let k x := initialiseFactor (ticketHypergraph T) a (f (key x))
    refine ⟨α,L,k,?_,?_,fun _ => rfl,fun x => boxed (key x)⟩
    · rw [initializedTicketTest,shape]
      simp only [singletonTest,List.map_map,Function.comp_def,List.map_cons,List.map_nil]
      rfl
    · rw [singletonSites]
      have eq : (fun x => (k x).site)=key := funext (fun _ => site _)
      rw [eq]
      exact nodup_key_of_injective_on L key nd inj
  cases j with
  | tail x =>
    exact assemble _ requestCode vacancyFactor (qND.filter _) (fun _ _ => requestCode_inj)
      (fun _ => rfl) (vacancy_initialized_box _ a a0 cap) rfl
  | guest i =>
    exact assemble _ requestCode vacancyFactor (qND.filter _) (fun _ _ => requestCode_inj)
      (fun _ => rfl) (vacancy_initialized_box _ a a0 cap) rfl
  | tip x =>
    exact assemble _ (fun z => arcCode z g) vacancyFactor (aND.filter _)
      (fun _ _ => arcCode_inj) (fun _ => rfl) (vacancy_initialized_box _ a a0 cap) rfl
  | witness t =>
    exact assemble _ (fun z => arcCode z g)
      (fun x => witnessFactor x (fun e => supportedTicket allow reserve t T[e])) (aND.filter _)
      (fun _ _ => arcCode_inj) (fun _ => rfl) (fun x => witness_initialized_box _ a a0 cap x _) rfl

theorem ticket_tests_certificate (qND : Q.Nodup) (aND : A.Nodup)
    (a0 : ∀ e,0≤a e) (cap : ∀ x,rowStock (initial (ticketHypergraph T)) x a≤1) :
    FractionalTests (ticketHypergraph T) a 3 1 1 (TerminalLabel v g) (everyLabel Q A)
      (initializedTicketTest T Q A allow reserve a)
      (fun j => testSites (initializedTicketTest T Q A allow reserve a j)) := by
  constructor
  · intro j _ t ht f hf
    obtain ⟨α,L,F,he,_,_,boxing⟩ := terminal_singleton T Q A allow reserve a qND aND a0 cap j
    rw [he] at ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    have h := List.mem_singleton.mp hf
    rw [h]
    exact boxing x
  · intro j _ t ht f hf
    obtain ⟨α,L,F,he,_,init,_⟩ := terminal_singleton T Q A allow reserve a qND aND a0 cap j
    rw [he] at ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    have h := List.mem_singleton.mp hf
    rw [h]
    exact congrArg Factor.ref (init x)
  · intro j _ t ht
    obtain ⟨α,L,F,he,_,_,_⟩ := terminal_singleton T Q A allow reserve a qND aND a0 cap j
    rw [he] at ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    simp
  · intro j _ x
    obtain ⟨α,L,F,he,hnd,_,_⟩ := terminal_singleton T Q A allow reserve a qND aND a0 cap j
    rw [he]
    exact singletonTests_degree L F hnd x
  · intro j _ t ht f hf
    exact List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨f,hf,rfl⟩⟩
  · intro j _
    obtain ⟨α,L,F,he,hnd,_,_⟩ := terminal_singleton T Q A allow reserve a qND aND a0 cap j
    rw [he]
    exact hnd

end BHPT.Binary
