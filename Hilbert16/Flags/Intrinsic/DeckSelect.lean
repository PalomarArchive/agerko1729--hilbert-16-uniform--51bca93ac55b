module

public import Hilbert16.Flags.Deck
public import Hilbert16.Flags.Intrinsic.SightRestriction

@[expose] public section

/-! Exact matching of the ordinary value and first real jet
lets an individual angular sample be tested by a whole deck. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p : ℝ} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}

lemma Matches.ready_rate {z : ℂ} {b b' : Fin (n+1) → ℂ → ℂ} {a : α} (h : L.Matches b b' z)
    (ha : L.Ready a) (i : Fin (n+1)) : L.rate a b i z.re = L.rate a b' i z.re :=
  h.rate i fun j _ hj => by
    have he : L.path a b j = L.path a (fun _ _ => 0) j := funext (fun u => L.free_path_independent a b _ u hj)
    rw [he]
    exact L.path_analytic_real ha _ (fun _ _ => rfl) (fun _ _ => analyticAt_const) j

namespace Deck
variable (D : L.Deck m ι) (bg) (T : L.TargetFamily m B (Y:=ι→ℂ))
structure Selects : Prop where
  anchor : D.a = T.anchor
  targets : ∀ᶠ x in m,D.seed x (T.place x)=T.ord x
  jets : ∀ᶠ x in m,L.Matches (background bg D.seed x) (T.background x) (T.place x)
  height : Tendsto (Complex.im ∘ T.place) m (𝓝 0)

variable {D bg T} (h : D.Selects bg T)
include h

theorem Selects.late : Tendsto T.select m (late m B) := by
  exact tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨tendsto_comap_iff.mpr tendsto_id,
    tendsto_principal.mpr T.lower⟩,tendsto_comap_iff.mpr h.height⟩

theorem Selects.shape [l.NeBot] :
    ∀ᶠ x in m,∀ A p i δ,T.place x ∈ L.targetActive (D.a x) (background bg D.seed x) A B p i δ ↔
      T.place x ∈ L.targetActive (T.anchor x) (T.background x) A B p i δ := by
  filter_upwards [D.far.eventually L.eventually_ready,h.jets] with x hx hm A p i δ
  rw [← h.anchor]
  simp only [targetActive,targetZone,targetCore,mem_ofPred_eq,FirstSector,cosine,hm.side,hm.path,hm.ready_rate hx]

theorem Selects.active [l.NeBot] (A p : ℝ) (i : Fin (n+1)) (δ : ℝ) :
    Tendsto T.select (T.part A p i δ) (D.active bg B i A p δ) := by
  refine tendsto_inf.mpr ⟨h.late.mono_left inf_le_left,tendsto_principal.mpr (eventually_inf_principal.mpr ?_)⟩
  exact h.shape.mono fun _ hx hu => (hx A p i δ).mpr hu

theorem Selects.overlap [l.NeBot] (A p : ℝ) (i : Fin (n+1)) (δ : ℝ) :
    Tendsto T.select (T.overlap A p i δ) (D.overlap bg B i A p δ) :=
  tendsto_inf.mpr ⟨(h.active _ _ _ _).mono_left inf_le_left,(h.active _ _ _ _).mono_left inf_le_right⟩

theorem Selects.point : (D.sample bg B).point ∘ T.select =ᶠ[m] T.point := by
  filter_upwards [h.targets,h.jets] with x hx hm
  refine Prod.ext (funext fun j => ?_) hx
  change Complex.exp (L.path (D.a x) (background bg D.seed x) j (T.place x)) = _
  rw [h.anchor,hm.path];rfl

end Deck
end Hilbert16.Flags.Layout
