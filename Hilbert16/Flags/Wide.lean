module

public import Hilbert16.Flags.FeedLimit

@[expose] public section

/-! A test with an extra compact parameter uses the same paths and the same costs. -/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type*} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {k : ℕ} {O : β → Set ℂ} (S : Set X)

def wide : L.Moving (m ×ˢ 𝓟 S) A B U p drift where
  a v := T.a v.1
  b v := T.b v.1
  D v := T.D v.1
  M := T.M
  N := T.N
  common v := T.common v.1
  d v := T.d v.1
  start v := T.start v.1
  large i := (T.large i).comp tendsto_fst
  gaps i j h := (T.gaps i j h).comp tendsto_fst

def pack (x : β × ℂ) (t : X) := ((x.1,t),x.2)
def keep (x : (β × X) × ℂ) := (x.1.1,x.2)

lemma every_wide {P : (β × X) × ℂ → Prop} :
    (∀ᶠ x in (T.wide S).points k (O ∘ Prod.fst), P x) ↔ ∀ᶠ x in T.points k O, ∀ t ∈ S, P (pack x t) := by
  rw [every,eventually_prod_principal_iff,every]
  constructor
  · exact fun h => h.mono fun x hx z hz hu t ht => hx t ht z hz hu
  exact fun h => h.mono fun x hx t ht z hz hu => hx z hz hu t ht

lemma wide_le {u : Filter (β × ℂ)} (hu : u ≤ T.points k O) :
    Tendsto (Function.uncurry pack) (u ×ˢ 𝓟 S) ((T.wide S).points k (O ∘ Prod.fst)) := by
  intro s hs
  exact eventually_prod_principal_iff.mpr (((T.every_wide S).mp hs).filter_mono hu)

def pairOrd (ord : β × ℂ → Y) (x : (β × X) × ℂ) := (ord (keep x),x.1.2)

variable [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ord : β × ℂ → Y} {J K : Set Y} {bg : Fin (n+1) → Y → ℂ}

lemma Inputs.wide {T : L.Moving m A B U p drift} (h : T.Inputs bg J K ord) (hs : IsCompact S) :
    (T.wide S).Inputs (fun j => bg j ∘ Prod.fst) (J ×ˢ S) (K ×ˢ S) (pairOrd ord) := by
  obtain ⟨M,hM⟩ := h.control
  refine ⟨fun _ hx => ⟨h.subset hx.1,hx.2⟩,⟨h.band.compact.prod hs,?_,?_⟩,?_,M,tendsto_fst.eventually hM⟩
  · exact (T.every_wide S (O := T.zone 0)).mpr (h.band.mem.mono fun _ hx _ ht => ⟨hx,ht⟩)
  · cases drift with
    | none => exact (T.every_wide S (O := T.zone 0)).mpr (h.band.hol.mono fun _ hx _ _ => hx.prod analyticAt_const)
    | some r => exact .of_forall fun _ => trivial
  exact (T.every_wide S (O := T.zone 0)).mpr (h.background.mono fun _ hx _ _ => hx)

omit [NormedSpace ℂ X] [NormedSpace ℂ Y] in
theorem wide_limit {V : Point n (Y × X) → ℂ} {g : Y × X → ℂ} {y : Y} {u : Filter (β × ℂ)}
    (hs : IsCompact S) (hc : ∀ t ∈ S, ContinuousAt g (y,t)) (hu : u ≤ T.points k O)
    (ho : Tendsto ord u (𝓝 y))
    (h : ∀ {v : Filter ((β × X) × ℂ)}, v ≤ (T.wide S).points k (O ∘ Prod.fst) →
      ∀ t ∈ S, Tendsto (pairOrd ord) v (𝓝 (y,t)) → Tendsto ((T.wide S).eval (pairOrd ord) V) v (𝓝 (g (y,t))))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in u, ∀ t ∈ S, ‖V ((T.point ord w).1,ord w,t)-g (y,t)‖ ≤ ε := by
  let P := fun x : (β × ℂ) × X => ‖V ((T.point ord x.1).1,ord x.1,x.2)-g (y,x.2)‖ ≤ ε
  suffices hh : ∀ᶠ w in u ×ˢ 𝓟 S, P w from eventually_prod_principal_iff.mp hh
  rw [eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro v hv
  have hx := tendsto_snd.mono_left hv
  obtain ⟨t,ht,ha⟩ := hs.ultrafilter_le_nhds' (v.map Prod.snd) (hx.eventually (eventually_mem_principal S))
  have ht' : Tendsto Prod.snd (v : Filter ((β × ℂ) × X)) (𝓝 t) := ha
  have hh := (ho.comp (tendsto_fst.mono_left hv)).prodMk_nhds ht'
  have hf := h ((T.wide_le S hu).mono_left hv) t ht (tendsto_map'_iff.mpr hh)
  have hg := (hc t ht).tendsto.comp ((tendsto_const_nhds (x := y)).prodMk_nhds ht')
  have hd := ((tendsto_map'_iff.mp hf).sub hg).norm
  rw [sub_self,norm_zero] at hd
  exact le_principal_iff.mpr (hd.eventually_le_const he)

end Hilbert16.Flags.Layout.Moving
