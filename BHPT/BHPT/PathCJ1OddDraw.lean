module
public import BHPT.PathCJ1MateReceipt

@[expose] public section

/-! Instantiate the permutation theorem with literal post-odd J1
pairs before any matched-edge selection. The ambient palette excludes
the unique paid special label, and the pair-multiplicity budget is
inherited from test 5 by a certified sublist. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge Relabel J1Census
variable {b m g : Nat}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

def oddPalette (o : V) := (List.finRange (hostOrder b)).erase o

theorem oddPalette_mem (o x : V) : x∈oddPalette o ↔ x≠o := by
  simp only [oddPalette,List.Nodup.mem_erase_iff (List.nodup_finRange _),List.mem_finRange,and_true]

theorem oddPalette_len (o : V) : (oddPalette o).length=2*b := by
  unfold oddPalette
  rw [List.length_erase_of_mem (List.mem_finRange o),List.length_finRange]
  unfold hostOrder
  omega

theorem oddPalette_nd (o : V) : (oddPalette o).Nodup :=
  (List.erase_sublist (a:=o)).nodup (List.nodup_finRange _)

theorem oddLong_sublist (S : Sweep I) (owner : Fin g→Fin m) :
    List.Sublist (oddLongPairs S owner) ((realAddresses C).map (endsAt I)) :=
  List.filter_sublist.map _

theorem draw_with_odd_mates {κ : Type} (S : Sweep I) (owner : Fin g→Fin m) (o : V)
    (H : Graph (hostOrder b)) (R : List (V→Bool))
    (K M Q : Nat) (bn : 1≤b)
    (specialPaid : ∀ a,startAt I a=o ∨ stopAt I a=o → a∈S.before)
    (U : List κ)
    (many : (R.length*(hostOrder b+1)^8)^2+U.length+(oddPalette o).length≤(2*b)^K)
    (E : κ→List (V×V)) (s t : κ→Bool)
    (active : ∀ i∈U,∀ e∈E i,e.1≠o ∧ e.2≠o ∧ e.1≠e.2)
    (cap : ∀ i∈U,∀ x≠o,(E i).countP (contains x)≤M)
    (pairCap : ∀ x y,x≠o → y≠o → y≠x →
      ((realAddresses C).map (endsAt I)).countP
        (fun e=>decide ((e.1=x ∧ e.2=y) ∨ (e.1=y ∧ e.2=x)))≤Q)
    (z : Rat) (z0 : 0<z)
    (jump : (dyadicScale (2*b) K z z0).scale*((2*max 1 (max M Q):Nat):Rat)≤1/2)
    (variance :
      let D := (dyadicScale (2*b) K z z0).scale*((2*max 1 (max M Q):Nat):Rat);
      2*D*D*((2*b:Nat):Rat)≤1/2) :
    ∃ W : List V, ∃ wp : W.Perm (oddPalette o),
      let L := layoutOfDraw o W (wp.length_eq.trans (oddPalette_len o)) (wp.nodup_iff.mpr (oddPalette_nd o))
        (fun h=>((oddPalette_mem o o).mp (wp.mem_iff.mp h)) rfl)
        (fun x h=>wp.mem_iff.mpr ((oddPalette_mem o x).mpr h))
      Drawn (oddPalette o) L H R z ∧
      (∀ i∈U,
        let μ := ((E i).length:Rat)*((sideWays b (s i) (t i):Rat) *
          (((oddPalette o).length:Rat)⁻¹ * ((((oddPalette o).length-1:Nat):Rat)⁻¹)));
        let score := endpointScore b (E i) (s i) (t i) W;
        -z<score-μ ∧ score-μ<z) ∧
      (∀ x≠o, Near (mateScore (oddLongPairs S owner) x W)
        ((J1Census.star (oddLongPairs S owner) x).length/2:Rat) z) := by
  have h : ∀ p∈oddLongPairs S owner,p.1≠o ∧ p.2≠o ∧ p.1≠p.2 :=
    oddLong_active S owner o specialPaid
  obtain ⟨W,wp,obs,edge,mate⟩ := draw o (oddPalette o) H R K M Q (oddPalette_nd o)
    (oddPalette_len o) bn (fun k=>((oddPalette_mem o o).mp k) rfl)
    (fun x hx=>(oddPalette_mem o x).mpr hx) U many E s t
    (fun i hi e he=>⟨(oddPalette_mem o e.1).mpr (active i hi e he).1,
      (oddPalette_mem o e.2).mpr (active i hi e he).2.1,(active i hi e he).2.2⟩)
    (fun i hi x hx=>cap i hi x ((oddPalette_mem o x).mp hx)) (oddLongPairs S owner)
    (fun e he=>⟨(oddPalette_mem o e.1).mpr (h e he).1,
      (oddPalette_mem o e.2).mpr (h e he).2.1,(h e he).2.2⟩)
    (fun x hx y hy ne=>Nat.le_trans ((oddLong_sublist S owner).countP_le (p:=_))
      (pairCap x y ((oddPalette_mem o x).mp hx) ((oddPalette_mem o y).mp hy) ne)) z z0 jump variance
  exact ⟨W,wp,obs,edge,fun x hx=>mate x ((oddPalette_mem o x).mpr hx)⟩

end BHPT.PathCase.StageG.CPanel
