module
public import BHPT.SmallCoreGreedyLower
public import BHPT.SmallCoreGreedyUpper

@[expose] public section

/-! A finite one-pool load balance bound on the very same greedy moves.
The preloaded sample need not be balanced: its small pointwise upper
bound suffices once the actual combined total is large. -/
namespace BHPT.SmallCore.RegularGreedy
variable {b : Nat}

private theorem max_mass_bound {α : Type} (L : List α) (f : α→Nat)
    (ne : L.map f≠[]) (u : α) (hu : u∈L) :
    f u≤(L.map f).max ne :=
  List.le_max_of_mem (List.mem_map.mpr ⟨u,hu,rfl⟩)

theorem one_pool_general_gap {S : Fin b→Nat} {L : List (Move b)}
    (law : Legal S L) (b2 : 2≤b) (d : Nat) (wide : b≤d*(b/2)) (ρ t s₀ s₁ : Rat) (ρ0 : 0<ρ) (marginRate : s₀+3*ρ<s₁)
    (t0 : 0≤t)
    (initial : ∀ x,(S x:Rat)≤s₀*t)
    (regime : (∀ x,S x=0) ∨ s₁*t*(b:Rat)≤
      ((mass (List.finRange b) S+weight L : Nat):Rat))
    (small : ∀ e∈L,(e.weight:Rat)≤2*ρ*t)
    (many : ∀ e∈L,b/2≤e.allowed.length)
    (nd : ∀ e∈L,e.allowed.Nodup)
    (missed : ∀ x,(omitted L (allowedAt x):Rat)≤ρ*t*(b:Rat)) :
    ∀ x y,(final S L x:Rat)≤(final S L y:Rat)+(3*(d:Rat)+2)*ρ*t := by
  let M := (L.map Move.weight).foldl max 0
  have foldBound (K : List Nat) (acc z : Nat) (h : z≤acc ∨ z∈K) :
      z≤K.foldl max acc := by
    induction K generalizing acc with
    | nil => simp at h; exact h
    | cons a K ih =>
      apply ih
      rcases h with ha|hm
      · exact Or.inl (Nat.le_trans ha (Nat.le_max_left _ _))
      · rcases List.mem_cons.mp hm with rfl|hm
        · exact Or.inl (Nat.le_max_right _ _)
        · exact Or.inr hm
  have foldUpper (K : List Nat) (acc : Nat) (p : Rat) (init : (acc:Rat)≤p)
      (items : ∀ z∈K,(z:Rat)≤p) : ((K.foldl max acc : Nat):Rat)≤p := by
    induction K generalizing acc with
    | nil => exact init
    | cons a K ih =>
      apply ih
      · by_cases h : acc≤a
        · rw [Nat.max_eq_right h]; exact items a List.mem_cons_self
        · rw [Nat.max_eq_left (by omega)]; exact init
      · exact fun z m => items z (List.mem_cons_of_mem _ m)
  have p0 := Rat.mul_nonneg (Rat.le_of_lt ρ0) t0
  have Msmall : (M:Rat)≤2*ρ*t := by
    apply foldUpper
    · have p := Rat.mul_nonneg (by decide : (0:Rat)≤2) p0
      grind
    · intro z zm
      obtain ⟨e,em,rfl⟩ := List.mem_map.mp zm
      exact small e em
  have fits : ∀ e∈L,e.weight≤M := fun e em =>
    foldBound _ _ _ (Or.inr (List.mem_map.mpr ⟨e,em,rfl⟩))
  have nonempty (f : Fin b→Nat) : (List.finRange b).map f≠[] := by
    intro empty
    have c := congrArg List.length empty
    simp at c
    omega
  let high := ((List.finRange b).map S).max (nonempty S)
  have high_all : ∀ x,S x≤high := fun x =>
    max_mass_bound _ S (nonempty S) x (List.mem_finRange x)
  obtain ⟨j,_,hj⟩ := List.mem_map.mp (List.max_mem (nonempty S))
  let low := ((List.finRange b).map (final S L)).min (nonempty (final S L))
  obtain ⟨i,_,hi⟩ := List.mem_map.mp (List.min_mem (nonempty (final S L)))
  change S j=high at hj
  change final S L i=low at hi
  have low_all (y : Fin b) : low≤final S L y :=
    List.min_le_of_mem (List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩)
  let D := omitted L (allowedAt i)
  have max_le : high≤low := by
    rcases regime with empty|rich
    · rw [←hj,empty]; exact Nat.zero_le _
    · by_cases done : high≤low
      · exact done
      · have bad : low<high := by omega
        have upper := min_total_bound (allowedAt i) (final S L i) high M
          (direct_ceiling law i) fits high_all
        rw [hi,Nat.max_eq_right (Nat.le_of_lt bad)] at upper
        have uq := Rat.natCast_le_natCast.mpr upper
        push_cast at uq
        have hq : (high:Rat)≤s₀*t := by rw [←hj]; exact initial j
        have hpos : 0<(high:Rat) := Rat.natCast_pos.mpr (by omega)
        have tp : 0<t := by grind
        have Dsmall : (D:Rat)≤ρ*t*(b:Rat) := missed i
        have cheap := Rat.mul_lt_mul_of_pos_right marginRate tp
        rw [Rat.add_mul] at cheap
        have bw : (0:Rat)<(b:Rat) := Rat.natCast_pos.mpr (by omega)
        have margin : s₀*t+3*(ρ*t)<s₁*t := by grind
        have paid := Rat.mul_lt_mul_of_pos_left margin bw
        have hM : (high:Rat)+(M:Rat)≤s₀*t+2*(ρ*t) := by
          rw [←Rat.mul_assoc]
          grind only [Rat.mul_assoc]
        have body := Rat.mul_le_mul_of_nonneg_left hM (Rat.le_of_lt bw)
        rw [Rat.mul_add] at body
        rw [Rat.mul_comm (ρ*t)] at Dsmall
        have add : (b:Rat)*((high:Rat)+(M:Rat))+(D:Rat)≤
            (b:Rat)*(s₀*t)+(b:Rat)*(2*(ρ*t))+(b:Rat)*(ρ*t) := by
          grind only
        have take := Rat.le_trans uq add
        rw [Rat.natCast_add] at rich
        have finish : s₁*t*(b:Rat)≤(b:Rat)*(s₀*t+3*(ρ*t)) := by
          apply Rat.le_trans (Rat.le_trans rich take)
          rw [Rat.mul_add]
          have z : (b:Rat)*(2*(ρ*t))+(b:Rat)*(ρ*t)=(b:Rat)*(3*(ρ*t)) := by
            grind only [Rat.mul_add]
          rw [Rat.add_assoc,z]
          exact Rat.le_refl
        rw [Rat.mul_comm (s₁*t)] at finish
        exact False.elim ((Rat.not_lt.mpr finish) paid)
  have bound := min_total_bound (allowedAt i) (final S L i) high M
    (direct_ceiling law i) fits high_all
  rw [hi,Nat.max_eq_left max_le] at bound
  intro x y
  have yl := Rat.natCast_le_natCast.mpr (low_all y)
  by_cases grows : S x<final S L x
  · let z := final S L x-low-M
    have lower := max_total_charge law x grows (b/2) low M low_all many nd fits
    change b*low+(b/2)*z≤_ at lower
    rw [Nat.mul_add] at bound
    have cover : (b/2)*z≤b*M+D := by omega
    have ratio : (b:Rat)≤(d:Rat)*(b/2:Nat) := by
      have q := Rat.natCast_le_natCast.mpr wide
      push_cast at q
      exact q
    have cq := Rat.natCast_le_natCast.mpr cover
    push_cast at cq
    have dm : (D:Rat)≤ρ*t*(b:Rat) := missed i
    have hsmall : (0:Rat)≤M := Rat.natCast_nonneg
    have bM := Rat.mul_le_mul_of_nonneg_right ratio hsmall
    have bD := Rat.mul_le_mul_of_nonneg_left ratio p0
    have cmp : (b/2:Nat)*(z:Rat)≤(b/2:Nat)*((d:Rat)*((M:Rat)+ρ*t)) := by
      grind only [Rat.mul_add,Rat.mul_assoc,Rat.mul_comm]
    have zcap := Rat.le_of_mul_le_mul_left cmp (Rat.natCast_pos.mpr (by omega : 0<b/2))
    have fcap : final S L x≤low+M+z := by unfold z; omega
    have fq := Rat.natCast_le_natCast.mpr fcap
    push_cast at fq
    have bigger := Rat.mul_le_mul_of_nonneg_left Msmall (Rat.natCast_nonneg (a:=d))
    have r0 : (low:Rat)≤(final S L y:Rat) := yl
    grind
  · have fv : final S L x≤low := by have h := high_all x; omega
    have fq := Rat.natCast_le_natCast.mpr fv
    have c : 0≤3*(d:Rat)+2 := Rat.add_nonneg
      (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (by decide)
    have total := Rat.mul_nonneg (Rat.mul_nonneg c (Rat.le_of_lt ρ0)) t0
    exact Rat.le_trans (Rat.le_trans fq yl) (by grind only)


/-- Compatibility specialization used by the even heavy-block row. -/
theorem one_pool_wide_gap {S : Fin b→Nat} {L : List (Move b)}
    (law : Legal S L) (b2 : 2≤b) (even : b=2*(b/2)) (ρ t : Rat) (ρ0 : 0<ρ) (ρcap : ρ≤(1:Rat)/1000000)
    (t0 : 0≤t)
    (initial : ∀ x,(S x:Rat)≤(11:Rat)/1000*t)
    (regime : (∀ x,S x=0) ∨ (20:Rat)/100*t*(b:Rat)≤
      ((mass (List.finRange b) S+weight L : Nat):Rat))
    (small : ∀ e∈L,(e.weight:Rat)≤2*ρ*t)
    (many : ∀ e∈L,b/2≤e.allowed.length)
    (nd : ∀ e∈L,e.allowed.Nodup)
    (missed : ∀ x,(omitted L (allowedAt x):Rat)≤ρ*t*(b:Rat)) :
    ∀ x y,(final S L x:Rat)≤(final S L y:Rat)+10*ρ*t := by
  have cmp : b≤2*(b/2) := Nat.le_of_eq even
  have scalar : (11:Rat)/1000+3*ρ<(20:Rat)/100 := by grind
  have raw := one_pool_general_gap law b2 2 cmp ρ t (11/1000) (20/100)
    ρ0 scalar t0 initial regime small many nd missed
  intro x y
  have h := raw x y
  have better := Rat.mul_le_mul_of_nonneg_right (by decide +kernel :
    (3*(2:Nat)+2:Rat)≤10) (Rat.mul_nonneg (Rat.le_of_lt ρ0) t0)
  grind only [Rat.mul_assoc]

end BHPT.SmallCore.RegularGreedy
