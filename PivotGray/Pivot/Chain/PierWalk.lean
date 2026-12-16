module
public import Pivot.Chain.Pier

/-!
# A prescribed pair of exterior rows

Any neighbour of the pure-right base can immediately precede it
on the first universal label. The only exceptional case in the
punctured strip is a single optional row other than the left row.
Its optional vertex has the reserved left-step label, so we finish
at that vertex and step directly to the reserved initial state.
-/
@[expose] public section
namespace Pivot.Pier
open Line
variable {k : Nat} (P : Pier k)

theorem hub_same {x y : State k} (_hx : P.Hub x) (_hy : P.Hub y)
    (i : Fin k) (same : ∀ j, j ≠ i → x j = y j) :
    x = y ∨ Flip x y := by
  by_cases eq : x i = y i
  · left
    funext j
    by_cases e : j = i
    · subst j; exact eq
    · exact same _ e
  · exact .inr ⟨i,eq,same⟩

theorem hub_mem {x : State k} (hx : P.Hub x) : P.Rest x ∧ P.d ∈ P.labels x :=
  ⟨hx.1,P.mem.mpr ⟨hx.2.1,fun e => (hx.2.2.ne e).elim⟩⟩

theorem hub_link {x y z : State k}
    (p : Link (fun v => P.Rest v ∧ P.d ∈ P.labels v) Flip x y)
    (hy : P.Hub y) (hz : P.Hub z) :
    Link (fun v => P.Rest v ∧ P.d ∈ P.labels v) Flip x z := by
  obtain ⟨i,yi,yl⟩ := hy.2.2
  obtain ⟨j,zj,zl⟩ := hz.2.2
  by_cases same : i = j
  · subst j
    rcases P.hub_same hy hz i (fun t h => (yl t h).trans (zl t h).symm) with eq | f
    · exact eq ▸ p
    · exact p.extend f (P.hub_mem hz)
  let v := Chain.set y j (z j)
  have dv : P.Desc v := by
    intro t
    by_cases eq : t = j
    · subst t
      rw [show v j = z j from Chain.set_self _ _ _]
      exact P.descent_neighbour hz.2.1 hz.2.2 j
    · rw [show v t = y t from Chain.set_other _ eq _]
      exact P.descent_neighbour hy.2.1 hy.2.2 t
  have vd := P.descent_options dv P.left_valid
  have mv : P.Rest v ∧ P.d ∈ P.labels v := by
    refine ⟨⟨P.base_of vd,fun e => P.descent_ne dv i (congrFun e i)⟩,P.mem.mpr ⟨vd,?_⟩⟩
    intro eq
    have e := congrFun eq j
    rw [show v j = z j from Chain.set_self _ _ _] at e
    exact (zj e).elim
  have yv : Flip y v := by
    refine ⟨j,?_,fun t h => (Chain.set_other _ h _).symm⟩
    rw [show v j = z j from Chain.set_self _ _ _,yl j (Ne.symm same)]
    exact Ne.symm zj
  have vz : Flip v z := by
    refine ⟨i,?_,?_⟩
    · rw [show v i = y i from Chain.set_other _ same _,zl i same]; exact yi
    · intro t h
      by_cases tj : t = j
      · subst t; exact Chain.set_self _ _ _
      rw [show v t = y t from Chain.set_other _ tj _,yl t h,zl t tj]
  exact (p.extend yv mv).extend vz (P.hub_mem hz)

theorem reach_left {x : State k} (hx : P.Rest x)
    {a : Nat} (ha : a ∈ P.labels x) (ad : a ≠ P.d) :
    Link (fun v => P.Rest v ∧ a ∈ P.labels v) Flip x P.L := by
  obtain ⟨W,sub,p⟩ := P.to_left hx (P.mem.mp ha).1
  exact ⟨W,fun y hy => ⟨(sub y hy).1,P.mem.mpr ⟨(sub y hy).2,fun _ => ad⟩⟩,p⟩

theorem connected : PathConnected (Options P.Rest P.labels P.a P.b) (StripAdj Flip) := by
  by_cases any : ∃ y, P.Hub y
  · obtain ⟨y,hy⟩ := any
    apply optionsConnected (a := y) Flip.symm
    intro x hx a ha _ _
    by_cases ad : a = P.d
    · subst a
      obtain ⟨vx,nx⟩ := P.mem.mp ha
      obtain ⟨z,hz,p⟩ := P.stop_short hx vx (fun e => nx e rfl)
      exact P.hub_link p hz hy
    · have hv := P.descent_options (P.descent_neighbour hy.2.1 hy.2.2) (P.mem.mp ha).1
      exact (P.reach_left hx ha ad).extend (Flip.symm hy.2.2)
        ⟨hy.1,P.mem.mpr ⟨hv,fun _ => ad⟩⟩
  · apply optionsConnected (a := P.L) Flip.symm
    intro x hx a ha _ _
    refine P.reach_left hx ha ?_
    intro e
    subst a
    obtain ⟨vx,nx⟩ := P.mem.mp ha
    obtain ⟨z,hz,_⟩ := P.stop_short hx vx (fun e => nx e rfl)
    exact any ⟨_,hz⟩

/-- If the sole optional row coincides with the initial row of
the requested traversal, then the base has one coordinate. All
distinct base states are adjacent in this case. -/
theorem start_hub (h : H k) {q : State k} (hq : P.Hub q) (e : Flip q P.U) :
    ∃ z, Hamilton P.Rest Flip q z := by
  obtain ⟨i,_,eq⟩ := e
  have all : ∀ j, j = i := fun j => Classical.byContradiction (fun ne =>
    P.descent_ne (P.descent_neighbour hq.2.1 hq.2.2) j (eq j ne))
  obtain ⟨_,xs,_,mem,_,_,_⟩ := P.remaining h
  obtain ⟨z,_,p⟩ := cliqueFrom xs ((mem q).mpr hq.1)
  refine ⟨z,(p.monoEdges ?_).congr mem⟩
  intro x _ y _ ne
  exact ⟨i,fun a => ne (funext (fun j => by rw [all j]; exact a)),fun j n => (n (all j)).elim⟩

theorem isolated {y : State k} (hy : P.Rest y) (active : Active P.labels P.a P.b y)
    (none : ¬ Active P.labels P.a P.b P.L)
    (only : ∀ x, P.Rest x → Active P.labels P.a P.b x → x = y) : P.Hub y := by
  obtain ⟨a,ha,na,nb⟩ := active
  have d : a = P.d := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨_,sub,p⟩ := P.reach_left hy ha ne
    exact none ⟨a,(sub _ p.ends.2).2,na,nb⟩
  subst a
  obtain ⟨vy,n⟩ := P.mem.mp ha
  obtain ⟨z,hz,_⟩ := P.stop_short hy vy (fun e => n e rfl)
  have e := only z hz.1 ⟨_,(P.hub_mem hz).2,P.da,P.db⟩
  exact e ▸ hz

theorem reserve {q : State k} {z : State k × Nat}
    (p : Hamilton (Sheet P.Rest P.labels) (StripAdj Flip) (q,P.a) z)
    (edge : StripAdj Flip z (P.L,P.d)) :
    Hamilton (Sheet P.Rest (options P.G)) (StripAdj Flip) (q,P.a) (P.L,P.d) := by
  have d : ∀ v, Sheet P.Rest P.labels v → v = (P.L,P.d) → False := by
    rintro _ h rfl
    exact (P.mem.mp h.2).2 rfl rfl
  apply (p.join (Hamilton.singleton _ _) d edge).congr
  rintro ⟨y,c⟩
  simp only [Sheet,P.mem,mem_options,Prod.mk.injEq]
  have left := P.left_rest
  have valid := P.left_valid
  grind

theorem enter (h : H k) {q : State k} (hq : P.Rest q) (e : Flip q P.U) :
    Hamilton (Sheet P.Rest (options P.G)) (StripAdj Flip) (q,P.a) (P.L,P.d) := by
  obtain ⟨v,listing⟩ := P.remaining h
  by_cases many : PluralOptions P.Rest P.labels P.a P.b ∨ Active P.labels P.a P.b P.L
  · obtain ⟨c,path⟩ := listing.arbitraryRails hq Flip.symm P.ab P.both P.connected many
    exact P.reserve path (.inr ⟨rfl,(P.mem.mp path.ends.2.2).2 rfl⟩)
  have solo : ∃ y, P.Rest y ∧ Active P.labels P.a P.b y ∧
      ∀ x, P.Rest x → Active P.labels P.a P.b x → x = y := by
    apply Classical.byContradiction
    intro no
    apply many
    left
    intro y hy ay
    apply Classical.byContradiction
    intro none
    exact no ⟨y,hy,ay,fun x hx ax => Classical.byContradiction fun ne => none ⟨x,hx,ax,ne⟩⟩
  obtain ⟨y,hy,ay,only⟩ := solo
  have hub := P.isolated hy ay (fun a => many (.inr a)) only
  have opt : Options P.Rest P.labels P.a P.b (y,P.d) := ⟨P.hub_mem hub,P.da,P.db⟩
  have finish : Hamilton (Sheet P.Rest P.labels) (StripAdj Flip) (q,P.a) (y,P.d) := by
    by_cases yq : y = q
    · subst q
      obtain ⟨_,path⟩ := P.start_hub h hub e
      exact path.singleOption hq Flip.symm P.ab P.both opt only (.inr (.inl rfl))
    · exact listing.singleOption hq Flip.symm P.ab P.both opt only (.inl yq)
  exact P.reserve finish (.inl ⟨hub.2.2,rfl⟩)

theorem prescribed (h : H k) {q : State k} (hq : P.G.Valid (addLast q P.a))
    (e : Flip q P.U) :
    Marked P.G.Valid Flip P.l P.r (addLast q P.a) (addLast P.U P.a) := by
  have rest : P.Rest q := ⟨P.base_of hq,e.ne⟩
  have first := liftRows P.G ((P.enter h rest e).rev (fun a => StripAdj.symmOf Flip.symm a))
  rw [addLast_eta] at first
  have bU : P.b ∈ options P.G P.U := by
    apply (mem_options _).mpr
    exact (P.order h).ends.2
  have aU : P.a ∈ options P.G P.U :=
    (mem_options _).mpr (replaceLast_exit _ ((mem_options _).mp bU) P.exit)
  have last := (clique _ aU bU P.ab).atPosition P.U Flip
  have l : Hamilton (Sheet (fun x => x = P.U) (options P.G)) (StripAdj Flip)
      (P.U,P.a) (P.U,P.b) := by
    apply last.congr
    intro z
    simp only [Sheet]
    exact and_congr_right fun eq => by rw [eq]
  have final := liftRows P.G l
  rw [addLast_eta] at final
  refine ⟨_,_,first,final,fun _ x y => x.2.2 y.2,?_,addLast_flip (.inl ⟨e,rfl⟩)⟩
  intro z
  have base : P.G.Valid z → P.Base (z ∘ Fin.castAdd 1) := fun hz =>
    P.base_of (c := z (Fin.last k)) (by rw [addLast_eta]; exact hz)
  simp only [Rest]
  grind

end Pivot.Pier
