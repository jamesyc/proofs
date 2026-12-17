module
public import BHPT.PathCPanelCenter

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks
variable {b : Nat}
local notation "V" => Fin (hostOrder b)

noncomputable def probes (H : Graph (hostOrder b)) (M : List (V→Bool)) :=
  M.flatMap fun m => (ShortWords.words (List.finRange (hostOrder b)) 8).map (poolLabel H m)

noncomputable def board (H : Graph (hostOrder b)) (M : List (V→Bool)) :=
  (probes H M).flatMap fun p => (probes H M).map (fun q => (p,q))

theorem card (H : Graph (hostOrder b)) (M : List (V→Bool)) :
    (board H M).length ≤ (M.length*(hostOrder b+1)^8)^2 := by
  let S := ShortWords.words (List.finRange (hostOrder b)) 8
  have sl : S.length≤(hostOrder b+1)^8 := by
    simpa only [List.length_finRange,S] using
      ShortWords.cardinal (List.finRange (hostOrder b)) 8
  have pl : (probes H M).length≤M.length*(hostOrder b+1)^8 := by
    unfold probes
    rw [ShortWords.flat_length _ _ S.length (by intros; exact List.length_map _)]
    exact Nat.mul_le_mul_left _ sl
  unfold board
  rw [ShortWords.flat_length _ _ (probes H M).length (by intros; exact List.length_map _),
    Nat.pow_two]
  exact Nat.mul_le_mul pl pl

theorem entry {H : Graph (hostOrder b)} {M : List (V→Bool)} {p : V→Bool}
    {X : List V} (hp : p∈M) (hx : X.length≤8) :
    poolLabel H p X ∈ probes H M := by
  refine List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨X,?_,rfl⟩⟩
  exact (ShortWords.mem_words ..).mpr ⟨hx,fun _ _ => List.mem_finRange _⟩

def hit (L : SideLayout b) (p q : V→Bool) (i : Fin b) :=
  p (L.left.toFun i) && q (L.right.toFun i)

def counted (L : SideLayout b) (p q : V→Bool) : Rat :=
  ((List.finRange b).countP (hit L p q):Rat)

theorem realized {W : List V} {o : V} (len : W.length=2*b) (nd : W.Nodup)
    (out : o∉W) (cover : ∀ x, x≠o → x∈W) (p q : V→Bool) :
    permIndexScore b (fun x y => p x && q y) W =
      counted (layoutOfDraw o W len nd out cover) p q := by
  unfold permIndexScore counted
  rw [←Arm.indicator_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have ih := i.isLt
  simp only [pairAt,List.getElem?_eq_getElem (by omega : 2*i.val<W.length),
    List.getElem?_eq_getElem (by omega : 2*i.val+1<W.length)]
  rfl

end BHPT.PathCase.StageG.CPanel
