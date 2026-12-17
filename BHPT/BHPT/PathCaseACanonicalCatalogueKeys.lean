module
public import BHPT.PathCaseAMarkedCatalogue
public import BHPT.PathCaseP2CanonicalSpurs
public import BHPT.TerminalNativeBoardMenu

@[expose] public section

/-! Enumerate the actual original K–job keys before the tape is
drawn: fixed labels and earlier predecessor labels are possible
coordinates, not guessed final embeddings. For each key, both
canonical SpurChain and baseline programmes use that same source. -/
namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary Decomp PinMerge PathCase AtomDecomposition.Expansion

variable {g K w l v c b r : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {B : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans B) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion}
    (clean : R.clean (S.flagged C high ok)) (v0 : 0<v)
variable {p ρ : Rat} {Paint : BulkPaint v g c} {ink : BulkInk c} {H : List (HubPlacement v g)}
variable (A : SparsePalette v g)

noncomputable def path_key_labels (e : NativeBoardKey ((S.trim C high ok).body) v)
    (i : Fin g) (x : Fin (W.family i).order) : Fin v :=
  if h : i=(((S.trim C high ok).body).job e.job).1 then
    e.fixed.getD ((R.origin e.job).sorted.fixed.idxOf (h ▸ x)) ⟨0,v0⟩
  else ⟨0,v0⟩

noncomputable def path_key_template (e : NativeBoardKey ((S.trim C high ok).body) v) : AtomTemplate v g :=
  R.table (S.path_key_labels C high ok (R:=R) v0 e) (fun _ _=>true) (fun _=>true) e.job

def PathKeyAdmissible (e : NativeBoardKey ((S.trim C high ok).body) v) : Prop :=
  let U := S.path_key_template C high ok (R:=R) v0 e
  (∀ i j,U.anchor i=U.anchor j→i=j) ∧ spread (rosterHome H) r (bulkBase U)

variable (law : Fin ((S.trim C high ok).body).jobs.length→EdgeLaw v) (trials : ∀ a,TrialBounds (law a) p)
    (ρ0 : 0<ρ)
    (supply : ∀ L : SparsePalette v g,InkSupply Paint ink (L.ground H r) ρ)
    (hcap : ∀ x,(rosterIncidence H x).length≤b)
    (thin : ∀ x,(A.forbidden x).length≤b)

noncomputable def path_key_cell (e : NativeBoardKey ((S.trim C high ok).body) v)
    (good : S.PathKeyAdmissible C high ok (R:=R) (H:=H) (r:=r) v0 e) :
    BulkLocal (S.path_key_template C high ok (R:=R) v0 e) Paint ink (rosterHome H) r p ρ where
  root := R.rooted (S.path_key_labels C high ok (R:=R) v0 e) (fun _ _=>true) (fun _=>true) e.job
  source := law e.job
  trials := trials e.job
  positive := (R.origin e.job).sorted.positive
  incident := (R.origin e.job).sorted.template_free_incident _ _ _ _
  injective := good.1
  ground := (A.withEarlier H r e.prior).ground H r
  rate := ρ0
  supply := supply (A.withEarlier H r e.prior)

noncomputable def path_catalogue_line (e : NativeBoardKey ((S.trim C high ok).body) v)
    (onList : e∈nativeBoardKeys ((S.trim C high ok).body) v)
    (good : S.PathKeyAdmissible C high ok (R:=R) (H:=H) (r:=r) v0 e) :
    PathCatalogueLine Paint ink H K (b+2*(b+1)^r) r p ρ where
  template := S.path_key_template C high ok (R:=R) v0 e
  cell := S.path_key_cell C high ok v0 A law trials ρ0 supply e good
  palette := A.withEarlier H r e.prior
  exactGround := rfl
  thin := A.earlier_budget H r _ (key_prior_small onList) hcap thin
  separated := good.2
  rank := (R.origin e.job).sorted.small
  boundary := (((S.trim C high ok).body).job e.job).2.boundary
  changes := S.pathSpurs C high ok clean (S.path_key_labels C high ok (R:=R) v0 e)
    (fun _ _=>true) (fun _=>true) e.job

noncomputable def canonical_path_lines :
    List (PathCatalogueLine Paint ink H K (b+2*(b+1)^r) r p ρ) := by
  classical
  exact (nativeBoardKeys ((S.trim C high ok).body) v).attach.filterMap fun e=>
    if good : S.PathKeyAdmissible C high ok (R:=R) (H:=H) (r:=r) v0 e.val ∧ e.val.reserve=false
    then some (S.path_catalogue_line C high ok clean v0 A law trials ρ0 supply hcap thin e.val e.property good.1)
    else none

theorem canonical_path_line_mem (e : NativeBoardKey ((S.trim C high ok).body) v) (m : e∈nativeBoardKeys ((S.trim C high ok).body) v)
    (plain : e.reserve=false) (good : S.PathKeyAdmissible C high ok (R:=R) (H:=H) (r:=r) v0 e) :
    S.path_catalogue_line C high ok clean v0 A law trials ρ0 supply hcap thin e m good∈
      S.canonical_path_lines C high ok clean v0 A law trials ρ0 supply hcap thin := by
  classical
  unfold canonical_path_lines
  exact List.mem_filterMap.mpr ⟨⟨e,m⟩,List.mem_attach _ _,dite_eq_left ⟨good,plain⟩⟩

theorem canonical_path_lines_count (h : Nat) (v2 : 2≤v) (jobs : ((S.trim C high ok).body).jobs.length≤v^h) :
    (S.canonical_path_lines C high ok clean v0 A law trials ρ0 supply hcap thin).length≤v^(h+6) := by
  unfold canonical_path_lines
  apply Nat.le_trans (List.length_filterMap_le ..)
  rw [List.length_attach]
  exact native_board_count v2 h jobs

end BHPT.AtomPrep.Parity.Program
