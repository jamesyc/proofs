module
public import BHPT.PathCLaunchQuotas

@[expose] public section

/-! Register the exact post-odd J₀ masks before drawing the sole
paired labelling. The matched-seven sweep touches only J₂ rows, so
these registered masks are still the actual D before masks later. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge
  Relabel J1Census ConditionalBanks
variable {b m j g : Nat}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

def oddRow (S : Sweep I) (o : V) (raw : Fin m→V→Bool) (i : Fin m) (x : V) : Bool :=
  raw i x && decide (x∉S.bannedSites i) && decide (x≠o)

theorem oddRow_afterFree (S : Sweep I) (L : SideLayout b) (raw : Fin m→V→Bool) (i : Fin m) :
    oddRow S L.special raw i = S.afterFree L raw i := rfl

def registeredRows (S : Sweep I) (o : V) (raw : Fin m→V→Bool) (dOwner : Fin j→Fin m) :
    List (V→Bool) :=
  full :: ((List.finRange m).map raw ++ (List.finRange j).map (fun i=>oddRow S o raw (dOwner i)))

theorem raw_registered (S : Sweep I) (o : V) (raw : Fin m→V→Bool) (dOwner : Fin j→Fin m) (i) :
    raw i∈registeredRows S o raw dOwner :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))

theorem odd_registered (S : Sweep I) (L : SideLayout b) (raw : Fin m→V→Bool)
    (dOwner : Fin j→Fin m) (i) :
    S.afterFree L raw (dOwner i)∈registeredRows S L.special raw dOwner := by
  rw [←oddRow_afterFree]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))

theorem postC_registered {S T : Sweep I} (L : SideLayout b)
    (raw : Fin m→V→Bool) (dOwner : Fin j→Fin m)
    (P : List (Work.Bill (G:=S.remainder) (g:=m)))
    (bills : T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub))
    (off : ∀ p∈P,∀ i,p.job.guest≠dOwner i) :
    required (fun i=>T.afterFree L raw (dOwner i)) ⊆ registeredRows S L.special raw dOwner := by
  intro f h
  rcases List.mem_cons.mp h with rfl|h
  · exact List.mem_cons_self ..
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [S.untouched_row P bills raw (dOwner i) (fun p hp=>off p hp i)]
    exact odd_registered S L raw dOwner i

structure OddLaunchDraw (S : Sweep I) (o : V) (raw : Fin m→V→Bool)
    (dOwner : Fin j→Fin m) (fOwner : Fin g→Fin m) (z : Rat) where
  perm : List V
  order : perm.Perm (oddPalette o)
  tests :
    let L := layoutOfDraw o perm (order.length_eq.trans (oddPalette_len o))
      (order.nodup_iff.mpr (oddPalette_nd o))
      (fun h=>((oddPalette_mem o o).mp (order.mem_iff.mp h)) rfl)
      (fun x h=>order.mem_iff.mpr ((oddPalette_mem o x).mpr h))
    Drawn (oddPalette o) L I.residual (registeredRows S o raw dOwner) z
  mates : ∀ x≠o,Near (mateScore (oddLongPairs S fOwner) x perm)
    ((star (oddLongPairs S fOwner) x).length/2:Rat) z

def OddLaunchDraw.layout {S : Sweep I} {o : V} {raw : Fin m→V→Bool}
    {dOwner : Fin j→Fin m} {fOwner : Fin g→Fin m} {z : Rat}
    (D : OddLaunchDraw S o raw dOwner fOwner z) : SideLayout b :=
  layoutOfDraw o D.perm (D.order.length_eq.trans (oddPalette_len o))
    (D.order.nodup_iff.mpr (oddPalette_nd o))
    (fun h=>((oddPalette_mem o o).mp (D.order.mem_iff.mp h)) rfl)
    (fun x h=>D.order.mem_iff.mpr ((oddPalette_mem o x).mpr h))

theorem draw_for_launch (S : Sweep I) (o : V) (raw : Fin m→V→Bool)
    (dOwner : Fin j→Fin m) (fOwner : Fin g→Fin m)
    (K Q : Nat) (bn : 1≤b)
    (specialPaid : ∀ a,startAt I a=o ∨ stopAt I a=o→a∈S.before)
    (many : ((registeredRows S o raw dOwner).length*(hostOrder b+1)^8)^2+
      (oddPalette o).length≤(2*b)^K)
    (pairCap : ∀ x y,x≠o→y≠o→y≠x→
      ((realAddresses C).map (endsAt I)).countP
        (fun e=>decide ((e.1=x ∧ e.2=y) ∨ (e.1=y ∧ e.2=x)))≤Q)
    (z : Rat) (z0 : 0<z)
    (jump : (dyadicScale (2*b) K z z0).scale*((2*max 1 Q:Nat):Rat)≤1/2)
    (variance : let D := (dyadicScale (2*b) K z z0).scale*((2*max 1 Q:Nat):Rat);
      2*D*D*((2*b:Nat):Rat)≤1/2) :
    Nonempty (OddLaunchDraw S o raw dOwner fOwner z) := by
  obtain ⟨W,wp,tests,_,mates⟩ := draw_with_odd_mates S fOwner o I.residual
    (registeredRows S o raw dOwner) K 0 Q bn specialPaid ([] : List Unit)
    (by simpa only [List.length_nil,Nat.add_zero] using many)
    (fun _=>[]) (fun _=>false) (fun _=>false) (by simp) (by simp) pairCap z z0
    (by simpa only [Nat.zero_max] using jump) (by simpa only [Nat.zero_max] using variance)
  exact ⟨W,wp,tests,mates⟩


theorem launch_board_count (S : Sweep I) (o : V) (raw : Fin m→V→Bool)
    (dOwner : Fin j→Fin m) (bn : 1≤b) (guests : m≤2*hostOrder b)
    (short : j≤m) {K : Nat} (wide : 41≤K) :
    ((registeredRows S o raw dOwner).length*(hostOrder b+1)^8)^2+
      (oddPalette o).length≤(2*b)^K := by
  let p := 2*b
  have p2 : 2≤p := by dsimp [p]; omega
  have p1 : 1≤p := by omega
  have n : hostOrder b=p+1 := rfl
  have len : (registeredRows S o raw dOwner).length=1+m+j := by simp [registeredRows]; omega
  have p8 : 8≤p^3 := Nat.pow_le_pow_left p2 3
  have m0 : 1+m+j≤4*p+5 := by omega
  have rBound : (registeredRows S o raw dOwner).length ≤p^4 := by
    rw [len,Nat.pow_succ]
    exact Nat.le_trans m0 (Nat.le_trans (by omega : 4*p+5≤8*p) (Nat.mul_le_mul_right p p8))
  have side : hostOrder b+1≤p^2 := by
    rw [n,Nat.pow_succ,Nat.pow_one]
    exact Nat.le_trans (by omega : p+1+1≤2*p) (Nat.mul_le_mul_right p p2)
  have raw := Nat.mul_le_mul rBound (Nat.pow_le_pow_left side 8)
  rw [←Nat.pow_mul,←Nat.pow_add] at raw
  have h := Nat.pow_le_pow_left raw 2
  rw [←Nat.pow_mul] at h
  change _ ≤ p^40 at h
  have hp : p≤p^40 := by
    simpa only [Nat.pow_one] using (Nat.pow_le_pow_right p1 (by decide : 1≤40))
  have hk : p^41≤p^K := Nat.pow_le_pow_right p1 wide
  have h2 : p^40+p≤p^41 := by
    rw [Nat.pow_succ]
    exact Nat.le_trans (by omega : p^40+p≤p^40*2) (Nat.mul_le_mul_left _ p2)
  rw [oddPalette_len]
  exact Nat.le_trans (Nat.add_le_add_right h p) (Nat.le_trans h2 hk)

end BHPT.PathCase.StageG.CPanel
