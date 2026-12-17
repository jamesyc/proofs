module
public import BHPT.AtomTraceJoint

@[expose] public section

namespace BHPT.AtomPrep

open Binary Coins Nibble
variable {v : Nat}

theorem oriented_swap (J : EdgeLaw v) (b : Bool) : (J.orient b).swap=J.orient (!b) := by
  cases b
  · exact edge_law_swap_back J
  · rfl

theorem trace_pair_old (F : List (WeightedTrace v)) (K : RevealStep v p) (j k : Nat) (y z : Fin v) :
    tracePair (reveal (freeStep K) F) (j+1) (k+1) y z=tracePair F j k y z := by
  unfold tracePair
  rw [←trace_free_old F K (fun s => atPos j y s*atPos k z s)]
  unfold traceMean
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  obtain ⟨u,_,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem trace_length_step (F : List (WeightedTrace v)) (K : RevealStep v p) (n : Nat)
    (len : ∀ s∈F,s.1.length=n) :
    ∀ t∈reveal (freeStep K) F,t.1.length=n+1 := by
  intro t tF
  obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp tF
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  change (y::s.1).length=n+1
  rw [List.length_cons,len s hs]

structure TrialBounds (J : EdgeLaw v) (p : Rat) where
  order_pos : 0<v
  point : ∀ b x,(J.orient b).onHost x≤p
  transition : ∀ b x y,(J.orient b).forward x y≤p

/-- Concrete histories of the ideal tree-indexed law. The list
records the polarity of each actual already assigned position in
reverse exposure order, not just a sequence of formal marginals. -/
structure IdealTrace (J : EdgeLaw v) (polarity : List Bool) where
  histories : List (WeightedTrace v)
  norm : totalTraceMass histories=1
  nonneg : ∀ s∈histories,0≤s.2
  length_exact : ∀ s∈histories,s.1.length=polarity.length
  marginal : ∀ (j : Fin polarity.length) y,
    traceMarginal histories j.val y=(J.orient polarity[j.val]).onHost y

def IdealTrace.root (J : EdgeLaw v) {p : Rat} (B : TrialBounds J p) (b : Bool) :
    IdealTrace J [b] := by
  let K := firstTrial (J.orient b) B.order_pos p (B.point b)
  let F : List (WeightedTrace v) := [([],1)]
  have H : totalTraceMass F=1 := by
    change (1:Rat)+0=1
    exact Rat.add_zero _
  have valid : ∀ s∈F,0≤s.2 := by intro s h; obtain rfl := List.mem_singleton.mp h; change (0:Rat)≤1; decide
  refine ⟨reveal (freeStep K) F, (trace_free_normalized F K).trans H, trace_nonnegative _ _ valid,
    trace_length_step F K 0 (fun s h => by obtain rfl := List.mem_singleton.mp h; rfl), ?_⟩
  intro j y
  have e : j.val=0 := by have h := j.isLt; simp only [List.length_singleton] at h; omega
  cases j with
  | mk k hk =>
    change k=0 at e
    subst k
    exact root_trace_marginal F (J.orient b) B.order_pos p (B.point b) H y

def childKernel (J : EdgeLaw v) {p : Rat} (B : TrialBounds J p) (b : Bool) (j : Nat) : RevealStep v p :=
  childTrial (J.orient b) B.order_pos p j (B.transition b)
    (fun y => by rw [oriented_swap]; exact B.point (!b) y)

def IdealTrace.extend (J : EdgeLaw v) {polarity : List Bool} (T : IdealTrace J polarity)
    {p : Rat} (B : TrialBounds J p) (parent : Fin polarity.length) :
    IdealTrace J ((!polarity[parent.val])::polarity) := by
  let b := polarity[parent.val]
  let K := childKernel J B b parent.val
  refine ⟨reveal (freeStep K) T.histories,
    (trace_free_normalized T.histories K).trans T.norm,trace_nonnegative _ _ T.nonneg,
    trace_length_step T.histories K _ T.length_exact,?_⟩
  intro i z
  cases i with
  | mk n hn =>
    cases n with
    | zero =>
      change traceMarginal (reveal (freeStep K) T.histories) 0 z=(J.orient (!b)).onHost z
      rw [←oriented_swap J b]
      exact (actual_edge_from_ideal_parent T.histories (J.orient b) B.order_pos p parent.val
        (B.transition b) (fun y => by rw [oriented_swap]; exact B.point (!b) y) z z (T.marginal parent)
        (fun s hs => by rw [T.length_exact s hs]; exact parent.isLt)).2
    | succ n =>
      have hn' : n<polarity.length := by simp only [List.length_cons] at hn; omega
      change traceMarginal (reveal (freeStep K) T.histories) (n+1) z=(J.orient (polarity[n]'hn')).onHost z
      rw [trace_old_marginal]
      exact T.marginal ⟨n,hn'⟩ z

/-- The physical edge density for the added parent-child edge. The
unconditional parent marginal comes from the actual preceding
ideal histories, and is not a new assumption about that edge. -/
theorem IdealTrace.extend_joint (J : EdgeLaw v) {polarity : List Bool} (T : IdealTrace J polarity)
    {p : Rat} (B : TrialBounds J p) (parent : Fin polarity.length) (y z : Fin v) :
    tracePair (T.extend J B parent).histories (parent.val+1) 0 y z=
      (J.orient polarity[parent.val]).joint (y,z)/((v:Rat)*(v:Rat)) := by
  let b := polarity[parent.val]
  exact (actual_edge_from_ideal_parent T.histories (J.orient b) B.order_pos p parent.val
    (B.transition b) (fun u => by rw [oriented_swap]; exact B.point (!b) u) y z (T.marginal parent)
    (fun s hs => by rw [T.length_exact s hs]; exact parent.isLt)).1

end BHPT.AtomPrep
