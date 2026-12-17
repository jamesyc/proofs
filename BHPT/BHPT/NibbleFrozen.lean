module
public import BHPT.NibbleLinearDrift
public import BHPT.NibbleTestScore

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

/-- Prior assignments are frozen at their actual value. A potential
reading at a retired position contributes no new removal and no drift. -/
def Factor.frozen (S : State G) (f : Factor v m) : Prop :=
  S.active f.site=false → f.base=f.ref

theorem Factor.read_inactive (S : State G) (f : Factor v m) (h : f.frozen S)
    (inactive : S.active f.site=false) (ω : Address v m→Bool) :
    f.read S ω=f.ref := by
  have off : liveAfter S f.site ω=false := by
    simp [liveAfter,remaining,inactive]
  have no (e : Fin m) (hx : f.site∈G.support e) :
      isolated S (fun e => ω (.inl e)) e=false := by
    apply inert_isolated
    cases a : (G.support e).all S.active
    · rfl
    · have h' := List.all_eq_true.mp a _ hx
      simp [inactive] at h'
  have zero : jumpSum S f.site f.value f.base ω=0 := by
    unfold jumpSum
    have e : (List.finRange m).map (fun e =>
        if f.site∈G.support e then (f.value e-f.base)*indicator (isolated S (fun e' => ω (.inl e')) e) else 0) =
        (List.finRange m).map (fun _ => (0:Rat)) := by
      apply List.map_congr_left
      intro e _
      by_cases he : f.site∈G.support e
      · rw [ite_eq_left he,no e he]
        simp [indicator]
      · exact ite_eq_right he
    rw [e,rat_sum_const,Rat.mul_zero]
  change potential S f.site f.value f.base f.ref ω=_
  rw [potential,ite_eq_right (by simp [off]),zero,Rat.add_zero,h inactive]

def changedNow (S : State G) (ω : Address v m→Bool) (x : Fin v) : Bool :=
  S.active x && !liveAfter S x ω

def Factor.delta (S : State G) (ω : Address v m→Bool) (f : Factor v m) (h : f.frozen S) : Delta where
  before := f.ref
  after := f.read S ω
  disturbed := changedNow S ω f.site
  fixed := fun hf => by
    cases a : S.active f.site
    · exact f.read_inactive S h a ω
    · have alive : liveAfter S f.site ω=true := by cases q : liveAfter S f.site ω <;> simp_all [changedNow]
      simp [Factor.read,potential,alive]

def roundDeltas (S : State G) (ω : Address v m→Bool) :
    (T : List (Factor v m)) → (∀ f∈T,f.frozen S) → List Delta
  | [],_ => []
  | f::T,h => f.delta S ω (h f (List.mem_cons_self ..)) ::
      roundDeltas S ω T (fun z hz => h z (List.mem_cons_of_mem f hz))

def referenceProduct (T : List (Factor v m)) : Rat := (T.map Factor.ref).prod

theorem roundDeltas_specs (S : State G) (T : List (Factor v m)) (h : ∀ f∈T,f.frozen S)
    (ω : Address v m→Bool) :
    productBefore (roundDeltas S ω T h)=referenceProduct T ∧
    productAfter (roundDeltas S ω T h)=termScore S T ω ∧
    (roundDeltas S ω T h).length=T.length ∧
    count (roundDeltas S ω T h) Delta.disturbed=count (T.map Factor.site) (changedNow S ω) ∧
    ∀ C, (∀ f∈T,f.Boxed C) → ∀ z∈roundDeltas S ω T h,Box z.before C ∧ Box z.after C := by
  induction T with
  | nil => simp [roundDeltas,productBefore,productAfter,referenceProduct,termScore,count]
  | cons a T ih =>
    obtain ⟨q,r,len,n,boxes⟩ := ih (fun f hf => h f (List.mem_cons_of_mem a hf))
    refine ⟨?_,?_,?_,?_,?_⟩
    · change a.ref*productBefore (roundDeltas S ω T _)=a.ref*referenceProduct T
      rw [q]
    · change a.read S ω*productAfter (roundDeltas S ω T _)=a.read S ω*termScore S T ω
      rw [r]
    · change (roundDeltas S ω T _).length+1=T.length+1
      rw [len]
    · change count (a.delta S ω _ :: roundDeltas S ω T _) _=count (a.site::(T.map Factor.site)) _
      rw [cons_count,cons_count,n]
      rfl
    · intro C H z hz
      change z∈(a.delta S ω _::roundDeltas S ω T _) at hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨(H a (List.mem_cons_self ..)).2.1,a.read_box S (H a (List.mem_cons_self ..)) ω⟩
      · exact boxes C (fun f hf => H f (List.mem_cons_of_mem a hf)) z hz

theorem reference_box (T : List (Factor v m)) (C : Rat) (h : ∀ f∈T, Box f.ref C) :
    Box (referenceProduct T) (C^T.length) := by
  induction T with
  | nil =>
    change Box 1 (C^0)
    rw [Rat.pow_zero]
    exact ⟨by decide,Rat.le_refl⟩
  | cons a T ih =>
    have ab := h a (List.mem_cons_self ..)
    have tail := ih (fun f hf => h f (List.mem_cons_of_mem a hf))
    change Box (a.ref*referenceProduct T) (C^(T.length+1))
    rw [Rat.pow_succ,Rat.mul_comm (C^T.length)]
    exact ab.mul tail

theorem linear_deltas_mean (S : State G) (T : List (Factor v m)) (h : ∀ f∈T,f.frozen S)
    (p : Address v m→Rat) (C E : Rat)
    (bound : ∀ f∈T, Box f.ref C ∧
      Box (expectation p (addresses v m) (f.read S)-f.ref) E) :
    Box (expectation p (addresses v m) (fun ω => firstOrder (roundDeltas S ω T h)))
      ((T.length:Rat)*C^(T.length-1)*E) := by
  induction T with
  | nil =>
    change Box (expectation p (addresses v m) (fun _ => 0)) (0*C^0*E)
    rw [exp_const,Rat.zero_mul,Rat.zero_mul]
    exact ⟨by grind,Rat.le_refl⟩
  | cons a T ih =>
    let H := fun f hf => h f (List.mem_cons_of_mem a hf)
    have aB := bound a (List.mem_cons_self ..)
    have tail := ih H (fun f hf => bound f (List.mem_cons_of_mem a hf))
    have rb := reference_box T C (fun f hf => (bound f (List.mem_cons_of_mem a hf)).1)
    have e : (fun ω => firstOrder (roundDeltas S ω (a::T) h)) = fun ω =>
        referenceProduct T*(a.read S ω-a.ref)+a.ref*firstOrder (roundDeltas S ω T H) := by
      funext ω
      change (a.read S ω-a.ref)*productBefore (roundDeltas S ω T H)+_ = _
      rw [(roundDeltas_specs S T H ω).1,Rat.mul_comm (a.read S ω-a.ref)]
      rfl
    rw [e,exp_add,exp_scale,expectation_sub,exp_const,exp_scale]
    have z := (rb.mul aB.2).add (aB.1.mul tail)
    simp only [List.length_cons,Nat.add_sub_cancel] at *
    cases T with
    | nil =>
      change Box (_+_) ((1:Rat)*C^0*E)
      change Box _ (C^0*E+C*(0*C^0*E)) at z
      simpa only [Rat.pow_zero,Rat.one_mul,Rat.zero_mul,Rat.mul_zero,Rat.add_zero] using z
    | cons f U =>
      change Box (_+_) ((((List.length U+1+1):Nat):Rat)*C^(List.length U+1)*E)
      have eq : C^(U.length+1)*E+C*(((U.length+1:Nat):Rat)*C^U.length*E)=
          (((U.length+1+1:Nat):Rat))*C^(U.length+1)*E := by
        rw [Rat.pow_succ,Rat.natCast_add]
        grind
      exact eq ▸ z

end BHPT.Nibble
