module
public import BHPT.SmallCorePrescribedAverage

@[expose] public section

/-! Exact prescribed-size sparse-list coloring, Mixed §6. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed

variable {b p : Nat} {G : BipartiteCopies b b p} {L : Fin b→Fin b→Prop}
variable {C : Paint G L} {want : Fin b→Nat}

abbrev eps : Rat := 1/1000000

private theorem numeric_no_closed (b k a z e d f u : Rat)
    (b0 : 0<b) (k0 : 0<k) (z0 : 0≤z) (d0 : 0≤d) (f0 : 0≤f) (u0 : 0≤u)
    (thin : k≤(49:Rat)/100*b)
    (dlim : d≤(1+eps)*k) (flim : f≤eps*k) (ulim : u≤(1+eps)*k)
    (total : a+z=b) (low : a*((1-eps)*k)≤e)
    (cover : b*k≤(2*u+f)*d+z*b)
    (endpts : 2*e+b*z≤b*(2*d+f)) : False := by
  have uCap : 2*u+f≤(2+3*eps)*k := by dsimp [eps] at *; grind
  have fCap : 2*d+f≤(2+3*eps)*k := by dsimp [eps] at *; grind
  have h₁ := Rat.mul_le_mul_of_nonneg_right uCap d0
  have c0 : 0≤(2+3*eps)*k := Rat.le_trans (Rat.add_nonneg (Rat.mul_nonneg (by decide +kernel) u0) f0) uCap
  have h₂ := Rat.mul_le_mul_of_nonneg_left dlim c0
  have h₃ := Rat.mul_le_mul_of_nonneg_left thin (Rat.le_of_lt k0)
  have small : (2+3*eps)*(1+eps)≥0 := by decide +kernel
  have h₄ := Rat.mul_le_mul_of_nonneg_left h₃ small
  have claim : b*((19:Rat)/1000*k)≤b*z := by
    dsimp [eps] at *
    have hb := Rat.mul_nonneg (Rat.le_of_lt b0) (Rat.le_of_lt k0)
    grind
  have big := Rat.le_of_mul_le_mul_left claim b0
  have h₅ := Rat.mul_le_mul_of_nonneg_left fCap (Rat.le_of_lt b0)
  have h₆ := Rat.mul_le_mul_of_nonneg_left
    (show (1:Rat)/100*b≤b/2-k by grind) z0
  have h₇ := Rat.mul_nonneg z0 (Rat.mul_nonneg (show 0≤eps by decide +kernel) (Rat.le_of_lt k0))
  have left_term : a=b-z := by grind
  rw [left_term] at low
  have low₂ := Rat.mul_le_mul_of_nonneg_left low (show (0:Rat)≤2 by decide +kernel)
  have upper_term : z*(b-2*k)≤5*eps*b*k := by
    dsimp only [eps] at *
    grind
  have paid : z*((1:Rat)/50*b)≤z*(b-2*k) := by
    have tw := Rat.mul_le_mul_of_nonneg_left h₆ (show (0:Rat)≤2 by decide +kernel)
    grind
  have final := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans paid upper_term)
    (show (0:Rat)≤50 by decide +kernel)
  have narrow : b*z≤b*((250*eps)*k) := by
    dsimp only [eps] at final ⊢
    grind
  have tiny := Rat.le_of_mul_le_mul_left narrow b0
  dsimp [eps] at *
  grind

theorem ClosedDeficit.impossible (S : ClosedDeficit C want)
    (k : Rat) (D F : Nat) (k0 : 0<k) (b0 : 0<b)
    (mass_eq : (p:Rat)=(b:Rat)*k) (thin : k≤(49:Rat)/100*(b:Rat))
    (total : mass (List.finRange b) want=p)
    (dleft : ∀ x,G.leftDegree x≤D) (dright : ∀ y,G.rightDegree y≤D)
    (dlim : (D:Rat)≤(1+eps)*k) (flim : (F:Rat)≤eps*k)
    (perTail : ∀ x,(forbiddenColors L x).length≤F)
    (perColor : ∀ j,(forbiddenSide L j).length≤F)
    (below : ∀ j,(1-eps)*k≤(want j:Rat)) (above : ∀ j,(want j:Rat)≤(1+eps)*k) :
    False := by
  obtain ⟨j,jB,jUnder⟩ := S.under
  have goodCount := Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.le_of_lt jUnder)) (above j)
  have cover := Rat.natCast_le_natCast.mpr (S.losing_side_lower j jB D F dleft dright (perColor j))
  push_cast at cover
  rw [mass_eq] at cover
  have upper := Rat.natCast_le_natCast.mpr (S.endpoint_average D F dleft dright perTail (S.load_pos total))
  push_cast at upper
  have split := congrArg (fun i : Nat => (i:Rat)) S.count_partition
  rw [Rat.natCast_add] at split
  exact numeric_no_closed _ _ _ _ _ _ _ _ (Rat.natCast_pos.mpr b0) k0
    Rat.natCast_nonneg Rat.natCast_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    thin dlim flim goodCount split (S.lower_count _ below) cover upper

private theorem initial_paint (D F : Nat) (room : D+F≤b)
    (dleft : ∀ x,G.leftDegree x≤D) (dright : ∀ y,G.rightDegree y≤D)
    (perTail : ∀ x,(forbiddenColors L x).length≤F) : Nonempty (Paint G L) := by
  classical
  let A := fun e : Fin p => (List.finRange b).filter (fun j => decide (L (G.left e) j))
  have avail e : D≤(A e).length := by
    have eq := Graph.length_filter_split (List.finRange b) (fun j => decide (L (G.left e) j))
    rw [List.length_finRange] at eq
    have alt : (List.finRange b).filter (fun j => !decide (L (G.left e) j))=
        forbiddenColors L (G.left e) := by
      unfold forbiddenColors
      rfl
    rw [alt] at eq
    have m := perTail (G.left e)
    change (A e).length+(forbiddenColors L (G.left e)).length=b at eq
    omega
  obtain ⟨color,legal,left,right⟩ := G.galvin dleft dright A
    (fun _ => (List.nodup_finRange _).filter _) avail
  exact ⟨⟨color,fun e => of_decide_eq_true (List.mem_filter.mp (legal e)).2,left,right⟩⟩

/-- M §6 with exact specified counts and arbitrary parallel copy IDs.
The integer degree/forbidden caps satisfy precisely the paper's
rational bounds; they may always be taken as the corresponding floors. -/
theorem exact_sizes (k : Rat) (D F : Nat) (k0 : 0<k) (b0 : 0<b)
    (mass_eq : (p:Rat)=(b:Rat)*k) (thin : k≤(49:Rat)/100*(b:Rat))
    (total : mass (List.finRange b) want=p)
    (dleft : ∀ x,G.leftDegree x≤D) (dright : ∀ y,G.rightDegree y≤D)
    (dlim : (D:Rat)≤(1+eps)*k) (flim : (F:Rat)≤eps*k)
    (perTail : ∀ x,(forbiddenColors L x).length≤F)
    (perColor : ∀ j,(forbiddenSide L j).length≤F)
    (below : ∀ j,(1-eps)*k≤(want j:Rat)) (above : ∀ j,(want j:Rat)≤(1+eps)*k) :
    ∃ D : Paint G L,∀ i,D.count i=want i := by
  have room : D+F≤b := by
    apply Rat.natCast_le_natCast.mp
    push_cast
    have thin' := Rat.mul_le_mul_of_nonneg_left thin (show 0≤1+2*eps by decide +kernel)
    have z : 0≤(b:Rat) := Rat.natCast_nonneg
    dsimp [eps] at *
    grind
  obtain ⟨C₀⟩ := initial_paint D F room dleft dright perTail
  rcases C₀.exact_or_closed want total with done | ⟨_,⟨S⟩⟩
  · exact done
  · exact (S.impossible k D F k0 b0 mass_eq thin total dleft dright
      dlim flim perTail perColor below above).elim

end BHPT.SmallCore.BipartiteCopies.Prescribed
