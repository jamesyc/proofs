module
public import BHPT.PhysicalFinal

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition BulkSnapshot Binary

/-- Worst-case footprint of a guard, already fixed before choosing any
pin or branch. The chronological rates use actual fresh occurrences, not
all vertices or all masks for all guests. -/
def freshWidth (v w l : Nat) : Nat := v/(8*w*l)

def railPairs (pair cap b : Nat) := (cap+b)/pair+1
def railHosts (v w l cap : Nat) := (2*v*(5*freshWidth v w l))/cap+1
def railWidth (v w K l r Δ pair cap b : Nat) :=
  freshWidth v w l+(4*(hubQuota w K v+1)+7)*(Δ+1)^r+
    2*railPairs pair cap b+2*(cap+b)+railHosts v w l cap

private theorem div_succ (a b : Nat) (pos : 0<b) : a≤(a/b+1)*b := by
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/b)]
  have h := Nat.div_add_mod a b
  have d := Nat.mod_lt a pos
  omega

variable {g K w l v : Nat} {F : Family g} (S : Stage F K w l v) (C : S.Crops)
    {r k Δ pair cap b : Nat}
    (w0 : 0<w) (l0 : 0<l) (few : g≤2*v)

include w0 l0 in
theorem fresh_width (i : Fin g) : (S.result C i).newOrder.length≤freshWidth v w l := by
  have prod := Nat.mul_le_mul_left (8*w) (Nat.mul_le_mul_right (S.result C i).newOrder.length
    (S.priced i).ordinary)
  refine (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by decide) w0) l0)).mpr ?_
  rw [Nat.mul_comm,Nat.mul_assoc]
  exact Nat.le_trans prod (S.guest_expenses C i).2.1

include w0 l0 few in
theorem rail_hosts (cap0 : 0<cap) :
    Series (fun i => 2*(S.result C i).linkCount+(S.result C i).newOrder.length) ≤
      railHosts v w l cap*cap := by
  have bound := series_le (fun i => 2*(S.result C i).linkCount+(S.result C i).newOrder.length)
    (fun _ => 5*freshWidth v w l) (fun i => by
      have a := S.fresh_width C w0 l0 i
      have b := AnchorTopology.Sound.link_bound _ (S.sound C i)
      omega)
  rw [series_flat] at bound
  exact Nat.le_trans (Nat.le_trans bound (Nat.mul_le_mul_right _ few)) (div_succ _ _ cap0)

theorem rail_charge (i : Fin g) (x : Fin (F i).order) (m : x∈(S.result C i).newOrder) :
    anchorCharge (S.result C) i x≤topCut w K v+1 := by
  have small := (S.sound C i).link_degree_le x
  have cap := S.caps C i x ((S.plans i).new_not_hub m)
  rw [anchorCharge,ite_eq_left m]
  exact Nat.add_le_add_right (Nat.le_trans small cap) _

include w0 l0 in
theorem rail_width (i : Fin g) :
    (S.result C i).newOrder.length+((S.result C i).skeleton.length+7)*(Δ+1)^r+
      2*railPairs pair cap b+2*(cap+b)+railHosts v w l cap ≤ railWidth v w K l r Δ pair cap b := by
  have sk : (S.result C i).skeleton.length≤4*(hubQuota w K v+1) :=
    Nat.le_trans (S.plans i).skeleton_bound (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (S.small_hubs C i) _))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (S.fresh_width C w0 l0 i) (Nat.mul_le_mul_right _ (Nat.add_le_add_right sk _)))
    _) _) _

include w0 l0 few in
def nativeRails {c : Nat} {R : (S.result C).Expansion} (G : BulkBoard R v c)
    (degree : ∀ x,(rosterIncidence G.bank.roster x).length≤Δ) (rk : 2*k≤G.reach)
    (pair0 : 0<pair) (cap0 : 0<cap) (i : Fin g) :
    G.Rails k pair cap b (railWidth v w K l G.reach Δ pair cap b) i :=
  ⟨S.meetings C,rk,pair0,cap0,Δ,degree,railPairs pair cap b,railHosts v w l cap,
    div_succ _ _ pair0,S.rail_hosts C w0 l0 few cap0,S.rail_width C w0 l0 i⟩

end BHPT.AtomPrep.Decomp.Stage
