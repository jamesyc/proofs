module
public import BHPT.PathCMatchedChoose

@[expose] public section

/-! The complete deterministic C.3 step from the measured original
J₂ stock and raw neighbour counts. The result is a physically clean
rather than artificially advertised Stage-C graph. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge

variable {b m q : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (S : Sweep A)
  (raw : Fin m→Fin (hostOrder b)→Bool)

theorem Sweep.pay_matched
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (special : ∀ a,startAt A a=L.special ∨ stopAt A a=L.special→a∈S.before)
    (odd : ∀ e∈A.residual.edges,e.low=L.special ∨ e.high=L.special→e∈S.edges)
    (d : CropAddress C)
    (J2 : List (Fin m)) (nd : J2.Nodup)
    (old : ∀ i∈J2,column (S.before.map Sigma.fst) i≤1)
    (cap : ∀ x≠L.special,column (visits (Work.entries S.bills)) x≤2*oddRadius (hostOrder b))
    (stock : ∀ i∈S.diagonals L,5*oddRadius (hostOrder b)+1≤(J2.filter (fun a =>
      raw a (L.left.toFun i) && raw a (L.right.toFun i))).length)
    (supply : ∀ i∈J2,q+1≤(Sweep.originalSevens (C:=C) i).length)
    (wide : 17*oddRadius (hostOrder b)<q)
    (room : ∀ a∈J2,∀ X : List (Fin (hostOrder b)), X.Nodup→X.length≤2→
      (∀ x∈X,x≠L.special)→40*oddRadius (hostOrder b)<
        (PathMenu.eligible (k:=0) S.remainder (fun _ => S.afterFree L raw a) 0 X).length) :
    ∃ T : Sweep A,Live L T.remainder ∧
      ∃ K : MatchedMenus S L raw,
        T.before=S.before++(List.finRange (S.diagonals L).length).map (fun i => (K.menus i).addr) ∧
        (∀ i,(K.menus i).addr.1∈J2) ∧
        (∀ a,((List.finRange (S.diagonals L).length).countP (fun i => (K.menus i).addr.1==a))≤
          oddRadius (hostOrder b)) ∧
        ∃ P : List (Work.Bill (G:=S.remainder) (g:=m)),
          T.edges=S.edges++physical (Work.entries P) ∧
          T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub) ∧
          ∀ x,column (visits (Work.entries P)) x≤2*oddRadius (hostOrder b) := by
  let base := (S.W.map Work.serial).sum+1
  have leOfMem (U : List Nat) (a : Nat) (h : a∈U) : a≤U.sum := by
    induction U with
    | nil => cases h
    | cons u U ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl|h
      · omega
      · have q := ih h
        omega
  have leSerial (U : List (CWork A)) (J : CWork A) (h : J∈U) :
      J.serial ≤ (U.map Work.serial).sum := leOfMem _ _ (List.mem_map.mpr ⟨J,h,rfl⟩)
  have sep : ∀ J∈S.W,J.serial<base := fun J h => Nat.lt_succ_of_le (leSerial _ J h)
  obtain ⟨K,guests,quota,fixed⟩ := MatchedMenus.choose S raw closed special J2 nd base old cap stock supply wide
  have liveRoom (i : MatchIndex S L) (z : Fin (originalLength (K.menus i).addr+1))
      (X : List (Fin (hostOrder b))) (nd : X.Nodup) (len : X.length≤2)
      (safe : ∀ x∈X,x≠L.special) :
      40*oddRadius (hostOrder b)<(PathMenu.eligible S.remainder (K.menus i).raw z X).length := by
    rw [K.raw_eq]
    exact room _ (guests i) X nd len safe
  obtain ⟨T,h,lab,p,edges,bills,cap⟩ := K.execute closed d base sep odd fixed quota liveRoom
  exact ⟨T,h,K,lab,guests,quota,p,edges,bills,cap⟩

end BHPT.PathCase.StageG
