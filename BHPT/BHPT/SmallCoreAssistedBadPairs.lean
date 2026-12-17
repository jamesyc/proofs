module
public import BHPT.SmallCoreAssistedClosedPairs

@[expose] public section

namespace BHPT.SmallCore.Assisted

variable {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
  (P : PartialEmbedding T.graph H old)

noncomputable def badTarget (g₀ g₁ : Fin T.order) :
    Test (Fin w)→List (Fin T.order×Fin w)
  | .single y => [(if (Classical.propDecidable (A.Adj (P.image g₀) y)).decide = true then g₀ else g₁,y)]
  | .pair a b => [(g₀,a),(g₁,b)]

private theorem head_target (g₀ g₁ : Fin T.order) (s : Test (Fin w)) :
    (badTarget (A:=A) P g₀ g₁ s).map Prod.snd=s.heads := by cases s <;> rfl

theorem bad_target_heads (g₀ g₁ : Fin T.order) (L : List (Test (Fin w))) :
    (L.flatMap (badTarget (A:=A) P g₀ g₁)).map Prod.snd=L.flatMap Test.heads := by
  induction L with
  | nil => rfl
  | cons s R ih => simp only [List.flatMap_cons,List.map_append,head_target,ih]

theorem bad_target_each (g₀ g₁ : Fin T.order) (s : Test (Fin w))
    (safe : match s with
      | .single y => A.Adj (P.image g₀) y ∨ A.Adj (P.image g₁) y
      | .pair a b => A.Adj (P.image g₀) a ∧ A.Adj (P.image g₁) b)
    (r : Fin T.order×Fin w) (rm : r∈badTarget (A:=A) P g₀ g₁ s) :
    (r.1=g₀ ∨ r.1=g₁) ∧ A.Adj (P.image r.1) r.2 := by
  classical
  cases s with
  | single y =>
    by_cases p : A.Adj (P.image g₀) y
    · have ax : r=(g₀,y) := by simpa [badTarget,p] using rm
      exact ax.symm ▸ ⟨.inl rfl,p⟩
    · have bx : r=(g₁,y) := by simpa [badTarget,p] using rm
      exact bx.symm ▸ ⟨.inr rfl,safe.resolve_left p⟩
  | pair a b =>
    have eq : r=(g₀,a) ∨ r=(g₁,b) := by simpa [badTarget] using rm
    exact eq.elim (fun e => e.symm ▸ ⟨.inl rfl,safe.1⟩)
      (fun e => e.symm ▸ ⟨.inr rfl,safe.2⟩)

theorem bad_target_usage (g₀ g₁ : Fin T.order) (sep : g₀≠g₁)
    (L : List (Test (Fin w))) (x : Fin T.order) :
    usage (L.flatMap (badTarget (A:=A) P g₀ g₁)) x≤L.length := by
  have one (s : Test (Fin w)) : usage (badTarget (A:=A) P g₀ g₁ s) x≤1 := by
    cases s with
    | single y =>
      have nd : ((badTarget (A:=A) P g₀ g₁ (.single y)).map Prod.fst).Nodup := by
        simp [badTarget]
      exact usage_ones _ nd x
    | pair a b =>
      have nd : ((badTarget (A:=A) P g₀ g₁ (.pair a b)).map Prod.fst).Nodup := by
        simp [badTarget,sep]
      exact usage_ones _ nd x
  induction L with
  | nil => simp [usage]
  | cons a R ih =>
    simp only [List.flatMap_cons,usage_add,List.length_cons]
    have p := one a
    omega

/-- From the actual constructed seed, recover the exact physical arcs
for the chosen bad-pair path. The common-neighbor replay does not need
to trust a nonanonymous aggregate guard quota. -/
theorem actual_bad_pair {E : DirectedSystem w} {g₀ g₁ : Fin T.order}
    (g₀old : g₀∈old) (g₁old : g₁∈old) (ne : g₀≠g₁)
    (g₀never : neverCenter E (P.image g₀)) (g₁never : neverCenter E (P.image g₁))
    (tests : List (Test (Fin w))) (tail : List (Fin T.order×Fin w))
    (seed good : List (Payment T w))
    (literal : seed.map (fun r => (r.1.1,r.2))=
      tail++tests.flatMap (badTarget (A:=A) P g₀ g₁))
    {a b : Fin w} (t : Test.pair a b∈tests) (aQuiet : neverCenter E a) (bQuiet : neverCenter E b) :
    Nonempty (PairReceipt E (directed P (seed++good)) a b) := by
  have find (g : Fin T.order) (x : Fin w) (h : (g,x)∈badTarget (A:=A) P g₀ g₁ (.pair a b)) :
      (P.image g,x)∈directed P (seed++good) := by
    have hm : (g,x)∈seed.map (fun r => (r.1.1,r.2)) := literal.symm ▸
      List.mem_append_right tail (List.mem_flatMap.mpr ⟨.pair a b,t,h⟩)
    obtain ⟨r,rm,k⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨r,List.mem_append_left good rm,
      Prod.ext (congrArg P.image (congrArg Prod.fst k)) (congrArg (fun a : Fin T.order×Fin w => a.2) k)⟩
  exact ⟨bad_pair_receipt (fun h => ne (P.injectiveOn g₀old g₁old h)) aQuiet bQuiet g₀never g₁never
    (find g₀ a List.mem_cons_self) (find g₁ b (List.mem_cons_of_mem _ List.mem_cons_self))⟩

end BHPT.SmallCore.Assisted
