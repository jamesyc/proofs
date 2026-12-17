module
public import BHPT.AtomRosterOverDensity

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g : Nat}

structure RosterDensity (H : List (HubPlacement v g)) (n A : Nat) (δ M : Rat) where
  O : Fin v→Fin v→Rat
  exceptional : List (Fin v)
  exceptional_bound : exceptional.length≤A
  normalized : ∀ y,anchorSum (O y)=(v:Rat)
  site_range : ∀ x y,¬(x∈exceptional ∧ y∈exceptional)→δ≤O x y ∧ O x y≤2-δ
  absolute : ∀ x y,Box (O x y) M
  residual : ∀ x y,O x y*(hostPinLoad H x:Rat)+O y x*(hostPinLoad H y:Rat)≤
    2*(n:Rat)*(1-δ)

theorem max_roster_site (H : List (HubPlacement v g)) (v0 : 0<v) :
    ∃ x : Fin v,∀ y,hostPinLoad H y≤hostPinLoad H x := by
  let L := (List.finRange v).map (hostPinLoad H)
  have nz : L≠[] := by
    have p : hostPinLoad H ⟨0,v0⟩∈L :=
      List.mem_map.mpr ⟨⟨0,v0⟩,List.mem_finRange _,rfl⟩
    intro e
    rw [e] at p
    exact List.not_mem_nil p
  obtain ⟨x,_,eq⟩ := List.mem_map.mp (List.max_mem nz)
  refine ⟨x,fun y => ?_⟩
  rw [eq]
  exact List.le_max_of_mem (List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩)

theorem density_from_greedy_roster {H : List (HubPlacement v g)} {R : List (HubRequest g)}
    (run : GreedyHubRun hubAdmissionList [] R H) (v0 : 0<v) (n k D : Nat)
    (n0 : 0<n) (k0 : 0<k) (nD : n≤D*k)
    (sorted : R.Pairwise fun a b => b.2≤a.2) (sizes : ∀ r∈R,k≤r.2 ∧ r.2≤n)
    (guest : ∀ i,guestPinLoad H i≤n) (host : ∀ x,hostPinLoad H x≤2*n-1)
    (θ α : Rat) (θ0 : 0<θ) (θ1 : θ≤1) (α0 : 0<α) (αθ : α≤θ/4)
    (mass : ((H.map HubPlacement.pins).sum:Rat)≤(1-θ)*(n:Rat)*(v:Rat))
    (vA : admissionLimit D≤v) (margin : 2*(admissionLimit D:Rat)*(v:Rat)⁻¹≤(α/2)*(θ/2)) :
    Nonempty (RosterDensity H n (admissionLimit D) (θ*α/2) (1+4/θ)) := by
  let δ := θ*α/2
  have u : δ≤θ*α := by
    have p := Rat.mul_nonneg (Rat.le_of_lt θ0) (Rat.le_of_lt α0)
    grind
  have w : δ≤α/2 := by
    have b := Rat.mul_le_mul_of_nonneg_right θ1 (Rat.le_of_lt α0)
    have d := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))
    simp only [Rat.one_mul] at d
    exact d
  have q : 0≤2*(n:Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  obtain ⟨x,L⟩ := max_roster_site H v0
  by_cases light : hostPinLoad H x≤n
  · let O := belowPinDensity (rosterLoadProfile H n v0) (1-α)
    obtain ⟨N,S,P⟩ := below_roster_density H n v0 n0 θ (1-α) α θ0 θ1 α0
      (by grind) (by grind) mass (fun y => Nat.le_trans (L y) light)

    have C : (2:Rat)≤1+4/θ := by
      have e := Rat.mul_le_mul_of_nonneg_right θ1 (Rat.le_of_lt (Rat.inv_pos.mpr θ0))
      rw [Rat.mul_inv_cancel θ (Rat.ne_of_gt θ0),Rat.one_mul] at e
      simp only [Rat.div_def]
      grind
    refine ⟨⟨O,[],Nat.zero_le _,N,fun x y _ => ⟨Rat.le_trans u (S x y).1,
      Rat.le_trans (S x y).2 (by grind)⟩,?_,fun x y => Rat.le_trans (P x y)
        (Rat.mul_le_mul_of_nonneg_left (by grind) q)⟩⟩
    intro x y
    have p := S x y
    exact ⟨by have a := p.1; have b := Rat.mul_nonneg (Rat.le_of_lt θ0) (Rat.le_of_lt α0); grind,
      Rat.le_trans p.2 (by grind)⟩
  · have over : n<hostPinLoad H x := by omega
    have h0 : hostPinLoad ([] : List (HubPlacement v g)) x < hostPinLoad H x := by
      change 0<_
      omega
    obtain ⟨S,m⟩ := run.last_insertion x n sorted
      (fun r rM => ⟨Nat.lt_of_lt_of_le k0 (sizes r rM).1,(sizes r rM).2⟩) (by simp) h0
    obtain ⟨r,rr,p⟩ := List.mem_map.mp m
    have kL : k≤S.last.pins := p ▸ (sizes r rr).1
    have s := S.exceptional_budget k D k0 kL nD host guest
    obtain ⟨N,T,P,E⟩ := over_roster_density H n v0 n0 θ α θ0 θ1 α0 αθ mass
      (fun y => Nat.le_trans (host y) (by omega)) x S over L _ vA s margin
    let O := overPinDensity (rosterLoadProfile H n v0) α
    exact ⟨⟨O,S.exceptional,s,N,fun y z h => ⟨Rat.le_trans w (T y z h).1,
      Rat.le_trans (T y z h).2 (by grind)⟩,E,fun y z => Rat.le_trans (P y z)
        (Rat.mul_le_mul_of_nonneg_left (by grind) q)⟩⟩

/-- Complete finite continuous-to-dyadic bank handoff for the actual
bounded old-hub roster, in either load regime. The only asymptotic
quantity used is the charged small forbidden family already stated
as the displayed numerical margin. -/
theorem actual_bank_from_calibrated_roster {H : List (HubPlacement v g)} {R : List (HubRequest g)}
    (run : GreedyHubRun hubAdmissionList [] R H) (n : Nat) (order : v=2*n+1)
    (guest : ∀ i,guestPinLoad H i≤n) (δ ρ ζ : Rat) (δ0 : 0<δ) (δ1 : δ≤1)
    (ρ0 : 0≤ρ) (ρδ : 8*ρ≤δ/2) (ζ0 : 0≤ζ) (ζδ : 8*ζ≤δ/2)
    (old : List (Edge v)) (skeleton : Fin g→List (Fin v)) (r A : Nat)
    {C : Rat} (S : RosterDensity H n A δ C) :
    let M := actualPinMask H old skeleton S.exceptional r
    ∃ P : NativeBank v g,
      P.named (rosterHome H) ∧ P.lines.Nodup ∧ P.lines=(rosterPins H M).map RosterPin.line ∧
      P.scale=inflation (1-ρ) ζ ∧
      ∀ a∈rosterPins H M,P.mass a.line=rosterBase S.O a.hub a.tip := by
  apply actual_roster_protected_bank n order H R run guest old skeleton S.exceptional r S.O δ ρ ζ
    (Rat.le_of_lt δ0) δ1 ρ0 ρδ ζ0 ζδ
  · intro h hh y included
    have safe : ¬(h.site∈S.exceptional ∧ y∈S.exceptional) := by
      rintro ⟨a,b⟩
      have no := actual_pin_mask_exception H old skeleton S.exceptional r hh a b
      rw [no] at included
      contradiction
    have w := S.site_range h.site y safe
    exact ⟨Rat.le_trans (Rat.le_of_lt δ0) w.1,w.2⟩
  · intro x y _ safe
    exact ⟨Rat.le_trans (Rat.le_of_lt δ0) (S.site_range x y safe).1,
      Rat.le_trans (Rat.le_of_lt δ0) (S.site_range y x (fun h => safe ⟨h.2,h.1⟩)).1,S.residual x y⟩

/-- The actual row-capped bank is obtained for the real family of pin
requests, rather than assumed as an extra initialization property. -/
theorem choose_actual_roster_bank {H : List (HubPlacement v g)} {R : List (HubRequest g)}
    (run : GreedyHubRun hubAdmissionList [] R H) (n : Nat) (order : v=2*n+1)
    (k D : Nat) (n0 : 0<n) (k0 : 0<k) (nD : n≤D*k)
    (sorted : R.Pairwise fun a b => b.2≤a.2) (sizes : ∀ r∈R,k≤r.2 ∧ r.2≤n)
    (guest : ∀ i,guestPinLoad H i≤n) (host : ∀ x,hostPinLoad H x≤2*n-1)
    (θ α : Rat) (θ0 : 0<θ) (θ1 : θ≤1) (α0 : 0<α) (αθ : α≤θ/4)
    (mass : ((H.map HubPlacement.pins).sum:Rat)≤(1-θ)*(n:Rat)*(v:Rat))
    (vA : admissionLimit D≤v) (margin : 2*(admissionLimit D:Rat)*(v:Rat)⁻¹≤(α/2)*(θ/2))
    (ρ ζ : Rat) (ρ0 : 0≤ρ) (ρδ : 8*ρ≤θ*α/4) (ζ0 : 0≤ζ) (ζδ : 8*ζ≤θ*α/4)
    (old : List (Edge v)) (skeleton : Fin g→List (Fin v)) (r : Nat) :
    ∃ S : RosterDensity H n (admissionLimit D) (θ*α/2) (1+4/θ),
      let M := actualPinMask H old skeleton S.exceptional r
      ∃ P : NativeBank v g,
        P.named (rosterHome H) ∧ P.lines.Nodup ∧ P.lines=(rosterPins H M).map RosterPin.line ∧
        P.scale=inflation (1-ρ) ζ ∧
        ∀ a∈rosterPins H M,P.mass a.line=rosterBase S.O a.hub a.tip := by
  have v0 : 0<v := by omega
  obtain ⟨S⟩ := density_from_greedy_roster run v0 n k D n0 k0 nD sorted sizes guest host
    θ α θ0 θ1 α0 αθ mass vA margin
  have d : 0<θ*α/2 := Rat.mul_pos (Rat.mul_pos θ0 α0) (Rat.inv_pos.mpr (by decide))
  have b : θ*α/2≤1 := by
    have α1 : α≤1 := by grind
    have q := Rat.mul_le_mul_of_nonneg_left α1 (Rat.le_of_lt θ0)
    grind
  have halve : θ*α/4=(θ*α/2)/2 := by
    simp only [Rat.div_def]
    have z : (4:Rat)⁻¹=(2:Rat)⁻¹*(2:Rat)⁻¹ := by decide +kernel
    rw [z]
    grind
  refine ⟨S,actual_bank_from_calibrated_roster run n order guest _ ρ ζ d b ρ0
    (halve ▸ ρδ) ζ0 (halve ▸ ζδ) old skeleton r _ S⟩

end BHPT.AtomPrep.PinMerge
