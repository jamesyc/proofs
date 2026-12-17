module
public import BHPT.PinDyadicMoments

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins
variable {l r m : Nat}

abbrev PlanAddress (m : Nat) := List Bool×MergeAddress m

def prependKey (b : Bool) (x : PlanAddress m) : PlanAddress m := (b::x.1,x.2)

def rootKey (u : MergeAddress m) : PlanAddress m := ([],u)

def planAddresses (m : Nat) : Nat→List (PlanAddress m)
  | 0 => []
  | n+1 => (((planAddresses m n).map (prependKey false))++
      ((planAddresses m n).map (prependKey true)))++
      ((mergeAddresses m).map rootKey)

def planProb (s : Rat) (k : PlanAddress m) : Rat := taggedProb s k.2

def readPlan (ω : PlanAddress m→Bool) : TreeCoins m := fun a t => ω (a,t)

theorem merge_address_mem (t : MergeAddress m) : t∈mergeAddresses m := by
  cases t with
  | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩)
  | inr x => exact List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩)

theorem plan_address_mem (n : Nat) (p : List Bool) (u : MergeAddress m)
    (h : p.length<n) : (p,u)∈planAddresses m n := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    cases p with
    | nil => exact List.mem_append_right _ (List.mem_map.mpr ⟨u,merge_address_mem u,rfl⟩)
    | cons b p =>
      have sub : p.length<n := by simp only [List.length_cons] at h; omega
      have E := ih p sub
      cases b
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(p,u),E,rfl⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(p,u),E,rfl⟩))

theorem key_injective (b : Bool) {u w : PlanAddress m} (e : prependKey b u=prependKey b w) : u=w := by
  have p := congrArg Prod.fst e
  have q := congrArg Prod.snd e
  exact Prod.ext (List.cons.inj p).2 q

theorem root_injective {u w : MergeAddress m} (e : rootKey u=rootKey w) : u=w :=
  congrArg Prod.snd e

theorem plan_addresses_nodup (m : Nat) (n : Nat) : (planAddresses m n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    unfold planAddresses
    have left : ((planAddresses m n).map (prependKey false)).Nodup :=
      List.pairwise_map.mpr (ih.imp (fun a e => a (key_injective false e)))
    have right : ((planAddresses m n).map (prependKey true)).Nodup :=
      List.pairwise_map.mpr (ih.imp (fun a e => a (key_injective true e)))
    have root : ((mergeAddresses m).map rootKey).Nodup :=
      List.pairwise_map.mpr ((merge_addresses_nodup m).imp (fun a e => a (root_injective e)))
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨left,right,?_⟩,root,?_⟩
    · intro a ha b hb e
      obtain ⟨A,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨B,_,rfl⟩ := List.mem_map.mp hb
      have t := congrArg Prod.fst e
      cases (List.cons.inj t).1
    · intro a ha b hb e
      obtain ⟨B,_,rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with ha|ha
      · obtain ⟨A,_,rfl⟩ := List.mem_map.mp ha
        cases congrArg Prod.fst e
      · obtain ⟨A,_,rfl⟩ := List.mem_map.mp ha
        cases congrArg Prod.fst e

theorem execute_reads_depth {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) {Ω Ω' : TreeCoins m} (d : Nat)
    (same : ∀ p,p.length<n→∀ t,Ω p t=Ω' p t) :
    executePlan P Ω d=executePlan P Ω' d := by
  induction P generalizing Ω Ω' with
  | leaf A => rfl
  | @fork n p q P Q sep ihP ihQ =>
    have L := ihP (Ω := fun a => Ω (false::a)) (Ω' := fun a => Ω' (false::a))
      (fun a h t => same (false::a) (by simp only [List.length_cons]; omega) t)
    have R := ihQ (Ω := fun a => Ω (true::a)) (Ω' := fun a => Ω' (true::a))
      (fun a h t => same (true::a) (by simp only [List.length_cons]; omega) t)
    have root : Ω []=Ω' [] := funext (fun t => same [] (by simp) t)
    simp only [executePlan,L,R,root]

theorem execute_splice {lines : Fin m→PinColor.Line l r} {n : Nat} {a b : Fin m→Bool}
    (P : DyadicPlan lines n a) (Q : DyadicPlan lines n b) (sep : ∀ x,a x=true→b x=false)
    (X Y Z : PlanAddress m→Bool) (d : Nat) :
    executePlan (.fork P Q sep)
      (readPlan (overlay ((planAddresses m n).map (prependKey false)) X
        (overlay ((planAddresses m n).map (prependKey true)) Y Z))) d=
      stableTagged (executePlan P (readPlan (X ∘ prependKey false)) d)
        (executePlan Q (readPlan (Y ∘ prependKey true)) d) (Z ∘ rootKey) d := by
  let L := (planAddresses m n).map (prependKey false)
  let R := (planAddresses m n).map (prependKey true)
  let W := overlay L X (overlay R Y Z)
  have noL key (b : Bool) (diff : b≠false) :
      prependKey b key∉L := by
    intro h
    obtain ⟨p,_,e⟩ := List.mem_map.mp h
    have eq := congrArg Prod.fst e
    exact diff (List.cons.inj eq).1.symm
  have rootL (u : MergeAddress m) : rootKey u∉L := by
    intro h
    obtain ⟨p,_,e⟩ := List.mem_map.mp h
    cases congrArg Prod.fst e
  have rootR (u : MergeAddress m) : rootKey u∉R := by
    intro h
    obtain ⟨p,_,e⟩ := List.mem_map.mp h
    cases congrArg Prod.fst e
  have eL : executePlan P (fun p => readPlan W (false::p)) d=
      executePlan P (readPlan (X ∘ prependKey false)) d := by
    apply execute_reads_depth
    intro p hi u
    have inL : prependKey false (p,u)∈L := List.mem_map.mpr ⟨(p,u),plan_address_mem n p u hi,rfl⟩
    change W (prependKey false (p,u))=X (prependKey false (p,u))
    simp only [W,overlay,ite_eq_left inL]
  have eR : executePlan Q (fun p => readPlan W (true::p)) d=
      executePlan Q (readPlan (Y ∘ prependKey true)) d := by
    apply execute_reads_depth
    intro p hi u
    have inR : prependKey true (p,u)∈R := List.mem_map.mpr ⟨(p,u),plan_address_mem n p u hi,rfl⟩
    change W (prependKey true (p,u))=Y (prependKey true (p,u))
    have h := noL (p,u) true (by decide)
    simp only [W,overlay,ite_eq_right h,ite_eq_left inR]
  have e0 : readPlan W []=Z ∘ rootKey := by
    funext u
    change W (rootKey u)=Z (rootKey u)
    simp only [W,overlay,ite_eq_right (rootL u),ite_eq_right (rootR u)]
  change stableTagged (executePlan P (fun p => readPlan W (false::p)) d)
    (executePlan Q (fun p => readPlan W (true::p)) d) (readPlan W []) d=_
  rw [eL,eR,e0]

/-- The dynamic tree expectation is the expectation of its one
literal global Bernoulli sample, with no resampling of shared bits. -/
theorem flat_plan_expectation {lines : Fin m→PinColor.Line l r} {n : Nat} {scope : Fin m→Bool}
    (P : DyadicPlan lines n scope) (s : Rat) (d : Nat) (F : StableMatching lines→Rat) :
    expectation (planProb s) (planAddresses m n) (fun w => F (executePlan P (readPlan w) d))=
      expectPlan P s d F := by
  induction P generalizing F with
  | leaf A => rfl
  | @fork n a b P Q sep ihP ihQ =>
    unfold planAddresses
    rw [List.append_assoc,expectation_overlay]
    have q (X : PlanAddress m→Bool) :
        expectation (planProb s) (((planAddresses m n).map (prependKey true))++
          ((mergeAddresses m).map rootKey))
          (fun w => F (executePlan (.fork P Q sep)
            (readPlan (overlay ((planAddresses m n).map (prependKey false)) X w)) d))=
          expectPlan Q s d (fun B => expectation (taggedProb s) (mergeAddresses m)
            (fun z => F (stableTagged (executePlan P (readPlan (X ∘ prependKey false)) d) B z d))) := by
      rw [expectation_overlay]
      simp only [execute_splice]
      have r (Y : PlanAddress m→Bool) :
          expectation (planProb s) ((mergeAddresses m).map rootKey)
            (fun t => F (stableTagged (executePlan P (readPlan (X ∘ prependKey false)) d)
              (executePlan Q (readPlan (Y ∘ prependKey true)) d) (t ∘ rootKey) d)) =
          expectation (taggedProb s) (mergeAddresses m)
            (fun z => F (stableTagged (executePlan P (readPlan (X ∘ prependKey false)) d)
              (executePlan Q (readPlan (Y ∘ prependKey true)) d) z d)) :=
        expectation_tag (planProb s) (mergeAddresses m) rootKey root_injective
          (fun z => F (stableTagged (executePlan P (readPlan (X ∘ prependKey false)) d)
            (executePlan Q (readPlan (Y ∘ prependKey true)) d) z d))
      simp only [r]
      have e := expectation_tag (planProb s) (planAddresses m n) (prependKey true) (key_injective true)
        (fun Y => expectation (taggedProb s) (mergeAddresses m)
            (fun z => F (stableTagged (executePlan P (readPlan (X ∘ prependKey false)) d)
              (executePlan Q (readPlan Y) d) z d)))
      rw [e]
      exact ihQ (fun B => expectation (taggedProb s) (mergeAddresses m)
        (fun z => F (stableTagged (executePlan P (readPlan (X ∘ prependKey false)) d) B z d)))
    simp only [q,expectPlan]
    have last := expectation_tag (planProb s) (planAddresses m n) (prependKey false) (key_injective false)
      (fun X => expectPlan Q s d (fun B => expectation (taggedProb s) (mergeAddresses m)
        (fun z => F (stableTagged (executePlan P (readPlan X) d) B z d))))
    rw [last]
    exact ihP (fun A => expectPlan Q s d (fun B => expectation (taggedProb s) (mergeAddresses m)
      (fun z => F (stableTagged A B z d))))

end BHPT.AtomPrep.PinMerge
