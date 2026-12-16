module
public import Pivot.Chain.WallPair

/-! # Opening the auxiliary cycle in the penultimate row

For both cases of §7.4, colour the designated first exit red and
all other additional exits blue. A jump from the first position is
permitted. Its label is blue, while the left exit there stays red.
-/
@[expose] public section
namespace Pivot.Wall
open Line
noncomputable section
variable {k m : Nat} (W : Wall k m)

theorem lowOrder (jump : HasJump W.G) :
    ∃ w, Flip W.u w ∧ Hamilton (fun x => W.slope.Valid x ∧ x ≠ W.u) Flip W.v w := by
  let C := fun (i : Fin k) (a : Nat) => ¬(i.val = 0 ∧ a = W.l i)
  obtain ⟨i,a,extra⟩ := W.fromJump jump
  obtain ⟨ex,nl,nr⟩ := W.extra_exit extra
  have blue : ∃ i a, Departure.Allowed W.slope W.u C i a :=
    ⟨i,a,ex,nr,fun h => nl h.2⟩
  obtain ⟨_,_,j,b,t,d,_,_,hb,hd,bp,seam,rp⟩ :=
    Departure.cyclePieces W.kpos (fun n hn => W.h n (by omega)) (fun n _ => inward_rule n)
      W.downLeft W.downRight W.downDiff W.downNoJump (C := C) (by simp [C]) blue
  have red : t.val = 0 ∧ d = W.l t := Classical.byContradiction hd.2.2
  have eq : Chain.set W.u t d = W.v := by
    funext s
    by_cases st : s = t
    · subst s
      simp [v,firstBreak,red.1,red.2]
    · have nz : s.val ≠ 0 := fun e => st (Fin.ext (e.trans red.1.symm))
      rw [Chain.set_other _ st]; simp [v,firstBreak,nz]
  have path := (bp.join rp Departure.disjoint seam).congr
    (Departure.partition W.downRight W.downNoJump W.downSingle)
  rw [eq] at path
  exact ⟨_,(Departure.flip_set hb.2.1).symm,path.rev Flip.symm⟩

theorem raw_step {i j : Fin (k+1)} {a : Nat}
    (h : W.M.head i a = some j ∨ (W.N.head i a = some j ∧ 0 < j.val)) :
    W.G.head (W.D.lo i) a = some (W.D.lo j) := by
  cases e : W.G.head (W.D.lo i) a with
  | none =>
    rcases h with h | ⟨h,_⟩
    · rw [W.project_none _ e] at h; contradiction
    · rw [W.project_none _ e] at h; contradiction
  | some z =>
    rcases W.D.onto z with ⟨q,rfl⟩ | ⟨t,rfl⟩
    · rcases h with h | ⟨h,_⟩
      · rw [W.project_lo _ e] at h; rw [Option.some.inj h]
      · rw [W.project_lo _ e] at h; rw [Option.some.inj h]
    · rcases h with h | ⟨h,lt⟩
      · rw [(W.project_hi e).1] at h; contradiction
      · rw [(W.project_hi e).2] at h
        have zero := Option.some.inj h
        subst j; exact False.elim (Nat.lt_irrefl 0 lt)

theorem noInnerStep {i j : Fin (k+1)} (lt : i.val+1<j.val)
    {a} (ma : a ∈ W.G.labels (W.D.lo i))
    (e : W.M.head i a = some j ∨ W.N.head i a = some j) : False := by
  have h := W.raw_step (e.imp_right fun e => ⟨e,by omega⟩)
  have last := W.cross _ _ lt _ ma h
  change j.val = k+1 at last
  omega

theorem noJumpM : ¬ HasJump W.M := by
  rintro ⟨_,_,lt,_,m,e⟩; exact W.noInnerStep lt m (.inl e)

theorem noJumpN : ¬ HasJump W.N := by
  rintro ⟨_,_,lt,_,m,e⟩; exact W.noInnerStep lt m (.inr e)

theorem forwardM : SingleForward W.M W.C := by
  intro i hi b mb eb
  have ec := (W.innerA i).2
  rw [rightHead,dite_eq_left hi] at eb ec
  exact W.simple _ _ _ mb (W.innerA _).1
    ((W.raw_step (.inl eb)).trans (W.raw_step (.inl ec)).symm)

theorem forwardN : SingleForward W.N W.R := by
  intro i hi b mb eb
  have ec := (W.innerR W.B i).2
  rw [rightHead,dite_eq_left hi] at eb ec
  exact W.simple _ _ _ mb (W.innerR W.B _).1
    ((W.raw_step (.inr ⟨eb,Nat.zero_lt_succ _⟩)).trans
      (W.raw_step (.inr ⟨ec,Nat.zero_lt_succ _⟩)).symm)

theorem lastExitsM {a : Nat} (ex : Exit W.M (Fin.last k) a) : a = W.e ∨ a = W.f := by
  cases h : W.G.head W.t a with
  | none => exact .inl (W.simple _ _ _ ex.1 W.internal.1 (h.trans W.internal.2.symm))
  | some z =>
    rcases W.D.onto z with ⟨q,rfl⟩ | ⟨j,rfl⟩
    · have he := W.project_lo W.A h
      have bad := ex.2.symm.trans he; contradiction
    · have z : j.val = 0 := by
        by_cases lt : 0 < j.val
        · have hh := W.cross W.t (W.D.hi j) (by simp [D]; omega) a ex.1 h
          change k+1+j.val = k+1 at hh; omega
        · omega
      have eq : j = 0 := Fin.ext z
      subst j
      refine .inr (W.simple _ _ _ ex.1 (W.P.c_mem W.t) ?_)
      change _ = W.G.head W.t (W.P.c W.t)
      rw [h,(W.P.forward W.t (by simp; omega)).2]
      simp [D,t,rightHead,Fin.ext_iff,show k+1 < k+1+m+1 by omega]

abbrev Opt := options W.M
abbrev cut (x : State k) := W.slope.Valid x ∧ x ≠ W.u
abbrev d := W.L (Fin.last k)

theorem pure {a} (ha : a ∈ W.Opt W.u) : a = W.e ∨ a = W.f := by
  by_cases e : a = W.f
  · exact .inr e
  have dep : Departs W.C (addLast W.u a) (Fin.last k) := by
    refine ⟨?_,by rw [addLast_high]; exact e⟩
    intro j hj
    exact addLast_low _ _ ⟨j.val,hj⟩
  have ex := departure_exit _ W.innerA W.noJumpM W.forwardM ((mem_options _).mp ha) dep
  rw [addLast_high] at ex
  exact W.lastExitsM ex

theorem option_iff {x a} (ha : a = W.e ∨ a = W.f) :
    a ∈ W.Opt x ↔ W.slope.Valid x := by
  rw [Opt,mem_options]
  rcases ha with rfl | rfl
  · have h := terminal_right W.M (W.innerR W.A) x
    rw [W.R_last] at h; exact h
  · exact terminal_right W.M W.innerA x

theorem live {x a} (ha : a ∈ W.Opt x) (ae : a ≠ W.e) (af : a ≠ W.f) : W.cut x := by
  refine ⟨((terminal_valid W.M x a).mp ((mem_options _).mp ha)).1,?_⟩
  intro eq
  subst x
  exact (W.pure ha).elim ae af

theorem connected :
    PathConnected (Options W.cut W.Opt W.f W.e) (StripAdj Flip) := by
  refine optionsConnected (a := W.l) Flip.symm ?_
  intro x hx a ha af ae
  obtain ⟨S,sub,p⟩ := orderedReset (fun z => W.M.Valid (addLast z a))
    (t := W.l) ((mem_options _).mp ha) (fun y hy i e =>
      reset_one W.M (W.innerL W.A) y a i hy e)
  exact ⟨S,fun y hy => ⟨W.live ((mem_options _).mpr (sub _ hy)) ae af,
    (mem_options _).mpr (sub _ hy)⟩,p⟩

theorem left_as_last : addLast W.l W.d = W.L := addLast_eta W.L

theorem fd : W.f ≠ W.d := Ne.symm (W.P.diff W.t)

theorem labelD : W.d ∈ W.Opt W.l := by
  rw [Opt,mem_options,W.left_as_last]
  exact valid_left _ (W.innerL W.A)

theorem secondLive (jump : HasJump W.G) :
    ∃ y, W.cut y ∧ W.l ≠ y ∧ Active W.Opt W.f W.e y := by
  obtain ⟨i,a,extra⟩ := W.fromJump jump
  obtain ⟨mb,j,arc⟩ := extra
  have ne := (W.extra_exit (i := i) (b := a) ⟨mb,j,arc⟩).2.1
  let y := Chain.set W.l i a
  have eq : addLast y W.d = Chain.set W.L (i.castAdd 1) a := by
    funext q
    cases q using Fin.addCases with
    | left q =>
      rw [addLast_low]
      by_cases qi : q = i
      · subst q; simp [y]
      · have nq : q.castAdd 1 ≠ i.castAdd 1 := fun e => qi (Fin.ext (congrArg (fun s : Fin (k+1) => s.val) e))
        rw [Chain.set_other W.L nq,show y q = W.l q from Chain.set_other _ qi _]; rfl
    | right q =>
      have z : q = 0 := by omega
      subst q
      change addLast _ _ (Fin.last k) = Chain.set _ _ _ (Fin.last k)
      rw [addLast_high,Chain.set_other _ (by simp [Fin.ext_iff]; omega)]
  have liveD : W.d ∈ W.Opt y := by
    rw [Opt,mem_options,eq]
    exact change_exit W.M (valid_left _ (W.innerL W.A)) ⟨mb,(W.project_hi arc).1⟩
  exact ⟨y,W.live liveD (Ne.symm W.el) (Ne.symm W.fd),
    fun e => ne ((Chain.set_self _ _ _).symm.trans (congrFun e.symm i)),
    W.d,liveD,Ne.symm W.fd,Ne.symm W.el⟩

end
end Pivot.Wall
