module
public import Pivot.Local.ChangedEnd

/-!
# Listing the new terminal choices

Every state in the new layer takes the first exit. Drop that exit
and contract the terminal vertex along its new choice. If its head
was the first vertex, both ends of the resulting line are prescribed.
In all other cases only the left end is needed.
-/
@[expose] public section
namespace Pivot.ClockFrame
open Line

variable {n m : Nat} (P : ClockFrame (n+1) m) {w : Nat} {y : State m}
    {f : Fin (n+2)} {x : State (n+2)} {a b : Nat} {z : State n}

def install (z : State n) (a : Nat) := addFirst (P.L 0) (addLast z a)
noncomputable def tipNet (y : State m) (a : Nat) :=
  (P.tail y).interior (interval n 1) (fun _ => a)

theorem install_last (z : State n) (a : Nat) : P.install z a (Fin.last (n+1)) = a :=
  (addFirst_succ _ _ (Fin.last n)).trans (addLast_high _ _)

theorem install_slice (z : State n) (a : Nat) : P.slice (P.install z a) = z :=
  funext fun i => (addFirst_succ (P.L 0) _ (i.castAdd 1)).trans (addLast_low _ _ _)

theorem install_eta (first : x 0 = P.L 0) :
    P.install (P.slice x) (x (Fin.last (n+1))) = x := by
  have e : addLast (P.slice x) (x (Fin.last (n+1))) = x ∘ Fin.succ :=
    addLast_eta (x ∘ Fin.succ)
  rw [install,e,← first,addFirst_eta]

theorem installedHead (c : P.Crossing w y f) (ha : P.NewChoice y a) :
    (P.tail y).head (Fin.last n) a = (removeFirst (n+1)).outside (some f) :=
  congrArg (removeFirst (n+1)).outside (P.newHead c ha)

theorem installedSingleton (c : P.Crossing w y f) (ha : P.NewChoice y a) :
    ((P.tail y).exterior (interval n 1)).Valid (fun _ => a) := by
  refine (single_valid _ a).mpr ⟨ha.1,?_⟩
  change (interval n 1).outside ((P.tail y).head (Fin.last n) a) = none
  rw [P.installedHead c ha]
  by_cases zero : f = 0
  · subst f
    rw [show (removeFirst (n+1)).outside (some 0) = none from
      (removeFirst (n+1)).outside_lo 0]
    rfl
  · have val : (0 : Fin (n+2)).val = 0 := rfl
    obtain ⟨i,rfl⟩ := P.isMiddle (by omega) c.below
    rw [show (removeFirst (n+1)).outside (some (P.middle i)) = some (i.castAdd 1) from
      (removeFirst (n+1)).outside_hi (i.castAdd 1)]
    exact (interval n 1).outside_lo i

theorem tipLabels (c : P.Crossing w y f) (ha : P.NewChoice y a) (hb : P.NewChoice y b) :
    P.tipNet y a = P.tipNet y b := by
  have e : (P.tail y).fixed (interval n 1) (fun _ => a) =
      (P.tail y).fixed (interval n 1) (fun _ => b) := by
    funext i
    have z : i = 0 := by omega
    subst i
    exact (P.installedHead c ha).trans (P.installedHead c hb).symm
  unfold tipNet Net.interior
  rw [e]

theorem install_valid (c : P.Crossing w y f) (ha : P.NewChoice y a)
    (hb : P.NewChoice y b) (z : State n) :
    (P.net y).Valid (P.install z b) ↔ (P.tipNet y a).Valid z := by
  have ex : Exit (P.net y) 0 (P.L 0) := ⟨(P.intL y 0).1,(P.intL y 0).2⟩
  rw [P.tipLabels c ha hb,install,first_valid _ ex]
  exact ((P.tail y).pasted_valid (interval n 1) z (fun _ => b)).trans
    (and_iff_right (P.installedSingleton c hb))

theorem tipLeft (y : State m) (a : Nat) : Left (P.tipNet y a) P.innerL :=
  int_left (P.tail y) (remove_first_left _ (P.intL y)) (fun _ => a)

theorem tipForward (y : State m) (a : Nat) : Forward (P.tipNet y a) P.innerR :=
  int_forward (P.tail y) (r := P.tailR) (fun i _ => rightTail _ (P.intR y) i) (fun _ => a)

theorem tipRight (c : P.Crossing w y f) (ha : P.NewChoice y a) (zero : f = 0) :
    Right (P.tipNet y a) P.innerR := by
  intro i
  by_cases hi : i.val+1<n
  · exact P.tipForward y a i hi
  · have last : i.val+1=n := by omega
    have hr : Right (P.tail y) P.tailR := rightTail _ (P.intR y)
    refine ⟨(hr _).1,?_⟩
    change (interval n 1).resolve ((P.tail y).fixed _ (fun _ => a))
      ((P.tail y).head (i.castAdd 1) (P.tailR (i.castAdd 1))) = rightHead i
    rw [(hr _).2,right_lo_last _ last (by decide : 0<1),
      show rightHead i = none by simp [rightHead,hi]]
    apply Split.resolve_eq
    apply Split.Trace.next
    change (interval n 1).Trace _ ((P.tail y).head (Fin.last n) a) none
    rw [P.installedHead c ha,zero,show (removeFirst (n+1)).outside (some 0) = none from
      (removeFirst (n+1)).outside_lo 0]
    exact .sink

theorem tipPath (h : ∀ j, j ≤ n → H j) (c : P.Crossing w y f) (ha : P.NewChoice y a) :
    ∃ z, Hamilton (P.tipNet y a).Valid Flip P.innerL z ∧ (f = 0 → z = P.innerR) := by
  by_cases zero : f = 0
  · exact ⟨_,to_full _ (h _ (Nat.le_refl _)) (P.tipLeft _ _) (P.tipRight c ha zero)
      P.inner_diff,fun _ => rfl⟩
  · obtain ⟨z,hz⟩ := oneEndedA h _ _ _ (P.tipLeft y a) (P.tipForward y a)
    exact ⟨z,hz,fun e => (zero e).elim⟩

theorem switchOffRight (c : P.Crossing w y f) (hx : P.Switch y x)
    (nz : f ≠ 0) : P.slice x ≠ P.innerR := by
  intro eq
  have no : ∀ j : Fin (n+2), 0 < j.val → (P.net y).head j (x j) ≠ some 0 := by
    intro j pos
    by_cases last : j = Fin.last (n+1)
    · subst j
      exact fun e => nz (Option.some.inj ((P.newHead c hx.2).symm.trans e))
    · obtain ⟨i,rfl⟩ := P.isMiddle pos (by simp [Fin.ext_iff] at last;omega)
      rw [show x (P.middle i) = P.R (P.middle i) from congrFun eq i,(P.intR _ _).2]
      unfold rightHead
      split
      · intro e; exact Nat.succ_ne_zero _ (congrArg Fin.val (Option.some.inj e))
      · exact fun e => by cases e
  have bad : ∀ j, Escapes ((P.net y).parent x) j → 0 < j.val → False := by
    intro j e
    induction e with
    | @exit j eq =>
      intro pos
      rcases P.endsOnly c c.valid j _ ⟨hx.1.1 _,eq⟩ with ⟨rfl,_⟩|⟨rfl,er⟩
      · simp at pos
      · exact (P.switchUp hx).2 (er.trans P.Rlast)
    | @step j t eq _ rec =>
      intro pos
      exact rec (Nat.pos_of_ne_zero (fun e => no j pos (eq.trans (congrArg some (Fin.ext e)))))
  exact bad (Fin.last (n+1)) (hx.1.2 _) (by simp)

theorem switchPath (h : ∀ j, j ≤ n → H j) (c : P.Crossing w y f)
    (bare : ¬ P.InternalCross) (calm : P.Calm y) :
    ∃ u v, Hamilton (P.Switch y) Flip u v ∧ Flip P.L u ∧ (f = 0 → P.slice v = P.innerR) := by
  obtain ⟨a,ha⟩ := P.hasChoice c bare calm
  obtain ⟨A,_,mem⟩ := nodupSelect (P.G.labels P.knot)
    (fun b => (P.net P.X).head (Fin.last (n+1)) b ≠ (P.net y).head (Fin.last (n+1)) b)
  obtain ⟨z,path,last⟩ := P.tipPath h c ha
  obtain ⟨b,_,all⟩ := path.strip_from A ((mem _).mpr ha)
  refine ⟨P.install P.innerL a,P.install z b,?_,?_,fun e => (P.install_slice z b).trans (last e)⟩
  · apply all.map (fun t => P.install t.1 t.2)
    · intro t _ s _ eq
      have e := addLast_inj (addFirst_inj eq).2
      exact Prod.ext e.1 e.2
    · intro t _ s _ e
      exact rest_flip _ (addLast_flip e)
    · intro x
      constructor
      · intro hx
        have front := P.upFirst c c.valid (P.switchUp hx)
        refine ⟨(P.slice x,x (Fin.last (n+1))),⟨?_,(mem _).mpr hx.2⟩,P.install_eta front⟩
        apply (P.install_valid c ha hx.2 _).mp
        rw [P.install_eta front]
        exact hx.1
      · rintro ⟨⟨s,d⟩,⟨hs,hd⟩,rfl⟩
        have he : P.NewChoice y d := (mem _).mp hd
        exact ⟨(P.install_valid c ha he _).mpr hs,by rw [P.install_last];exact he⟩
  · have ne : P.L (Fin.last (n+1)) ≠ a := fun e => P.noLoop c (P.upLeft P.X).1 (e.symm ▸ ha)
    exact P.install_eta (x := P.L) rfl ▸
      rest_flip (P.L 0) (addLast_flip (x := P.innerL) (y := P.innerL) (.inr ⟨rfl,ne⟩))

end Pivot.ClockFrame
