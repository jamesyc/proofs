module
public import BHPT.AtomRosterJointMake

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Binary Coins Nibble
variable {v g : Nat}

theorem over_regular_sources (H : List (HubPlacement v g)) (n : Nat) (v0 : 0<v) (n0 : 0<n)
    (θ α : Rat) (θ0 : 0<θ) (θ1 : θ≤1) (α0 : 0<α) (αθ : α≤θ/4)
    (mass : ((H.map HubPlacement.pins).sum:Rat)≤(1-θ)*(n:Rat)*(v:Rat))
    (cap : ∀ y,hostPinLoad H y≤2*n) (x : Fin v) (S : LastHubInsertion H x n)
    (over : n<hostPinLoad H x) (maximal : ∀ y,hostPinLoad H y≤hostPinLoad H x)
    (A : Nat) (vA : A≤v) (small : S.exceptional.length≤A)
    (margin : 2*(A:Rat)*(v:Rat)⁻¹≤(α/2)*(θ/2)) :
    ∃ B : RosterJointBook H n A (θ*α/2) (1+16/θ) (rosterLoadProfile H n v0),B.RegularSources := by
  let P := rosterLoadProfile H n v0
  let a := 1-α
  let b := (n:Rat)⁻¹*(hostPinLoad S.prior x:Rat)
  let w := (n:Rat)⁻¹*(S.last.pins:Rat)
  let η := 2*(A:Rat)*(v:Rat)⁻¹
  let δ := θ*α/2
  let M := 1+16/θ
  let Z := S.exceptional
  obtain ⟨⟨δ0,δα,δθ⟩,aQ,Mtwo⟩ := theta_alpha_scalar θ α θ0 θ1 α0 αθ
  have α1 : α≤1 := Rat.le_trans aQ (by decide +kernel)
  have a0 : 0≤a := (Rat.le_iff_sub_nonneg _ _).mp α1
  have a1 : a≤1 := by dsimp only [a]; grind
  have ah : α/2≤1 := by
    have p := Rat.mul_le_mul_of_nonneg_right α1 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))
    rw [Rat.one_mul] at p
    exact Rat.le_trans p (by decide +kernel)
  have lim : η≤θ/2 := by
    have e := Rat.mul_le_mul_of_nonneg_right ah
      (Rat.mul_nonneg (Rat.le_of_lt θ0) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2))))
    rw [Rat.one_mul] at e
    exact Rat.le_trans margin e
  have G := actual_over_geometry H n v0 n0 θ θ0 θ1 mass cap x S over maximal A vA small lim
  have stock : 0<P.stock := by have s := G.stock; grind
  have non (y) : 0<P.load y := by
    have p : 0<θ/2 := Rat.mul_pos θ0 (Rat.inv_pos.mpr (by decide))
    have f := Rat.le_trans G.wmin (G.all y).1
    grind
  obtain ⟨N,T,Ph,E⟩ := over_roster_density H n v0 n0 θ α θ0 θ1 α0 αθ mass cap x S over maximal A vA small margin
  let O := overPinDensity P α
  let R := overResidual P a
  let Q := fun src => SignedJointLaw.over P a (hubLawDen P b src)
  let allowed := fun src y => decide (hubLawAllowed Z src y)
  have dM : 1+4/θ≤M := by
    have p := Rat.mul_le_mul_of_nonneg_right (show (4:Rat)≤16 by decide) (Rat.le_of_lt (Rat.inv_pos.mpr θ0))
    simp only [M,Rat.div_def]
    grind
  let Pins : RosterDensity H n A δ M := ⟨O,Z,small,N,
    fun x y ok => ⟨Rat.le_trans δα (T x y ok).1,Rat.le_trans (T x y ok).2 (by dsimp only [δ]; grind)⟩,
    fun x y => (E x y).weaken dM,
    fun x y => Rat.le_trans (Ph x y) (Rat.mul_le_mul_of_nonneg_left (by dsimp only [δ]; grind)
      (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))⟩
  have rex : ∀ y z,R y z=1-(P.load y*Pins.O y z+P.load z*Pins.O z y)/2 :=
    fun y z => (over_pin_residual P α y z (non y) (non z)).symm
  refine ⟨⟨Pins,Q,R,allowed,?_,fun _ => rfl,?_,?_,?_,?_,?_,rex,?_⟩,
    fun x out y => decide_eq_true (show hubLawAllowed Z (some x) y from Or.inl out)⟩
  · intro y
    funext z
    exact SignedJointLaw.over_first_pins P α y z
  · intro src y fail
    cases src with
    | none => change true=false at fail; contradiction
    | some z =>
      change y∈Z
      by_cases yz : y∈Z
      · exact yz
      · have yes : hubLawAllowed Z (some z) y := Or.inr yz
        have e : allowed (some z) y=true := decide_eq_true yes
        exact Bool.noConfusion (e.symm.trans fail)
  · intro src y h
    have yes : hubLawAllowed Z src y := of_decide_eq_true h
    obtain ⟨⟨al,au⟩,bl,bu⟩ := G.marginal_ranges v0 θ0 θ1 α α0 αθ margin src y yes
    change δ≤(Q src).first y ∧ (Q src).first y≤2-δ ∧ δ≤(Q src).second y ∧ (Q src).second y≤2-δ
    exact ⟨Rat.le_trans δα al,Rat.le_trans au (by dsimp only [δ]; grind),
      Rat.le_trans δα bl,Rat.le_trans bu (by dsimp only [δ]; grind)⟩
  · intro src y z h q
    exact Rat.le_trans δα (G.joint_positive v0 θ0 θ1 α α0 αθ lim src y z (of_decide_eq_true h) (of_decide_eq_true q))
  · intro src y z
    exact G.global_joint_bound v0 θ0 a a0 a1 src y z
  · intro src y z
    exact (SignedJointLaw.over_symmetry P a (hubLawDen P b src) (Rat.ne_of_gt stock) y z).symm
  · intro y z
    have lo := roster_residual_interval v0 n0 Pins R rex y z
    have mean := roster_normalized_mean_nonneg H n v0 n0
    have pos := Rat.mul_nonneg (Rat.le_of_lt α0) (Rat.mul_nonneg
      (Rat.add_nonneg (Rat.le_of_lt (non y)) (Rat.le_of_lt (non z)))
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2))))
    have p := Rat.mul_nonneg a0 mean
    exact ⟨lo,by simp only [R,overResidual,LoadProfile.stock,a,Rat.div_def]; grind⟩

/-- The actual sorted greedy placement supplies one and the same
old-hub density, nonhub law, and common symmetrized residual at
all physical names. The small exceptional set is charged. -/
theorem regular_source_all {H : List (HubPlacement v g)} {R : List (HubRequest g)}
    (run : GreedyHubRun hubAdmissionList [] R H) (v0 : 0<v) (n k D : Nat)
    (n0 : 0<n) (k0 : 0<k) (nD : n≤D*k)
    (sorted : R.Pairwise fun a b => b.2≤a.2) (sizes : ∀ r∈R,k≤r.2 ∧ r.2≤n)
    (guest : ∀ i,guestPinLoad H i≤n) (host : ∀ x,hostPinLoad H x≤2*n-1)
    (θ α : Rat) (θ0 : 0<θ) (θ1 : θ≤1) (α0 : 0<α) (αθ : α≤θ/4)
    (mass : ((H.map HubPlacement.pins).sum:Rat)≤(1-θ)*(n:Rat)*(v:Rat))
    (vA : admissionLimit D≤v) (margin : 2*(admissionLimit D:Rat)*(v:Rat)⁻¹≤(α/2)*(θ/2)) :
    ∃ B : RosterJointBook H n (admissionLimit D) (θ*α/2) (1+16/θ) (rosterLoadProfile H n v0),B.RegularSources := by
  obtain ⟨x,L⟩ := max_roster_site H v0
  by_cases light : hostPinLoad H x≤n
  · exact below_regular_sources H n (admissionLimit D) v0 n0 θ α θ0 θ1 α0 αθ mass
      (fun y => Nat.le_trans (L y) light)
  · have over : n<hostPinLoad H x := by omega
    have h0 : hostPinLoad ([] : List (HubPlacement v g)) x<hostPinLoad H x := by
      change 0<_
      omega
    obtain ⟨S,m⟩ := run.last_insertion x n sorted
      (fun r rM => ⟨Nat.lt_of_lt_of_le k0 (sizes r rM).1,(sizes r rM).2⟩) (by simp) h0
    obtain ⟨r,rr,p⟩ := List.mem_map.mp m
    have h : k≤S.last.pins := p ▸ (sizes r rr).1
    have s := S.exceptional_budget k D k0 h nD host guest
    exact over_regular_sources H n v0 n0 θ α θ0 θ1 α0 αθ mass
      (fun y => Nat.le_trans (host y) (by omega)) x S over L _ vA s margin

theorem over_joint_book (H : List (HubPlacement v g)) (n : Nat) (v0 : 0<v) (n0 : 0<n)
    (θ α : Rat) (θ0 : 0<θ) (θ1 : θ≤1) (α0 : 0<α) (αθ : α≤θ/4)
    (mass : ((H.map HubPlacement.pins).sum:Rat)≤(1-θ)*(n:Rat)*(v:Rat))
    (cap : ∀ y,hostPinLoad H y≤2*n) (x : Fin v) (S : LastHubInsertion H x n)
    (over : n<hostPinLoad H x) (maximal : ∀ y,hostPinLoad H y≤hostPinLoad H x)
    (A : Nat) (vA : A≤v) (small : S.exceptional.length≤A)
    (margin : 2*(A:Rat)*(v:Rat)⁻¹≤(α/2)*(θ/2)) :
    Nonempty (RosterJointBook H n A (θ*α/2) (1+16/θ) (rosterLoadProfile H n v0)) := by
  obtain ⟨B, _⟩ := over_regular_sources H n v0 n0 θ α θ0 θ1 α0 αθ mass cap x S over maximal A vA small margin
  exact ⟨B⟩

theorem joint_from_greedy_roster {H : List (HubPlacement v g)} {R : List (HubRequest g)}
    (run : GreedyHubRun hubAdmissionList [] R H) (v0 : 0<v) (n k D : Nat)
    (n0 : 0<n) (k0 : 0<k) (nD : n≤D*k)
    (sorted : R.Pairwise fun a b => b.2≤a.2) (sizes : ∀ r∈R,k≤r.2 ∧ r.2≤n)
    (guest : ∀ i,guestPinLoad H i≤n) (host : ∀ x,hostPinLoad H x≤2*n-1)
    (θ α : Rat) (θ0 : 0<θ) (θ1 : θ≤1) (α0 : 0<α) (αθ : α≤θ/4)
    (mass : ((H.map HubPlacement.pins).sum:Rat)≤(1-θ)*(n:Rat)*(v:Rat))
    (vA : admissionLimit D≤v) (margin : 2*(admissionLimit D:Rat)*(v:Rat)⁻¹≤(α/2)*(θ/2)) :
    Nonempty (RosterJointBook H n (admissionLimit D) (θ*α/2) (1+16/θ) (rosterLoadProfile H n v0)) := by
  obtain ⟨B, _⟩ := regular_source_all run v0 n k D n0 k0 nD sorted sizes guest host θ α θ0 θ1 α0 αθ mass vA margin
  exact ⟨B⟩

end BHPT.AtomPrep.PinMerge
