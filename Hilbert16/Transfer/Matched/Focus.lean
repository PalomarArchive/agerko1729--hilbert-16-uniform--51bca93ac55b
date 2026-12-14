module

public import Hilbert16.Transfer.Matched.Root
public import Hilbert16.Transfer.Matched.Escape

@[expose] public section

/-! Ordinary limits of the endpoint arguments. A finite incoming
position retains the lateral choice. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {α : Type*} {l : Filter α} {Y κ : α → ℝ} {v : α → Site} {s t d γ C : ℝ}
open Transfer.Sector (half Row)
open Transfer.Sector.Root (Scene)
variable {e : α → Bool} {e₀ : Bool} {q₀ : Option ℂ}

structure Focus (l : Filter α) (v : α → Site) (e : α → Bool) (e₀ : Bool) (q₀ : Option ℂ) (d s : ℝ) : Prop where
  far : q₀ = none → Tendsto (fun i => ‖q (v i)‖) l atTop
  fixed : ∀ w,q₀ = some w → w ∈ (half e₀ d).region ∧ 1 < ‖w‖ ∧
    Tendsto (fun i => q (v i)) l (𝓝 w) ∧ ∀ᶠ i in l,e i=e₀
  slow : Tendsto (fun i => Scene.ratio s (q (v i)) (Q (v i))) l (𝓝 0)
  stretch : Tendsto (fun i => Scene.ratio s (home (v i) true) (Q (v i))) l (𝓝 1)
  drift : Tendsto (fun i => Scene.ratio s (q (v i)) (Q (v i))*diff (q (v i)) (home (v i) true)) l (𝓝 0)

lemma Escapes.comp (A : Escapes l κ v) {β : Type*} {m : Filter β} {f : β → α} (hf : Tendsto f m l) :
    Escapes m (κ ∘ f) (v ∘ f) :=
  ⟨A.depth.comp hf,fun t ht => hf.eventually (A.slow t ht),
    by obtain ⟨c,hc,h⟩ := A.large; exact ⟨c,hc,hf.eventually h⟩⟩

lemma home_grows (A : Tendsto κ l atTop) (h : ∀ᶠ i in l,Admissible (e i) C (v i) ∧ κ i ≤ 2*‖Q (v i)‖) :
    Tendsto (fun i => ‖home (v i) true‖) l atTop := by
  refine tendsto_atTop_mono' _ (h.mono fun i hi => ?_) (A.const_mul_atTop (by norm_num : (0:ℝ)<1/4))
  linarith [hi.1.home_scale hi.2]

namespace Focus
variable (B : Focus l v e e₀ q₀ d s)
include B

lemma comp {β : Type*} {m : Filter β} {f : β → α} (hf : Tendsto f m l) : Focus m (v ∘ f) (e ∘ f) e₀ q₀ d s :=
  ⟨fun h => (B.far h).comp hf,fun w hw =>
    let h := B.fixed w hw
    ⟨h.1,h.2.1,h.2.2.1.comp hf,hf.eventually h.2.2.2⟩,B.slow.comp hf,B.stretch.comp hf,B.drift.comp hf⟩

lemma scaled_log (out : Bool) :
    Tendsto (fun i => Scene.ratio s (q (v i)) (Q (v i))*diff (q (v i)) (home (v i) out)) l (𝓝 0) := by
  cases out
  · simp [home,diff]; exact tendsto_const_nhds
  exact B.drift

lemma inverse (out : Bool) (hr : Tendsto (fun i => ‖home (v i) true‖) l atTop) :
    Tendsto (fun i => (home (v i) out)⁻¹) l (𝓝 (if out then 0 else (q₀.getD 0)⁻¹)) := by
  have hi (f : α → ℂ) (h : Tendsto (fun i => ‖f i‖) l atTop) : Tendsto (fun i => (f i)⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [norm_inv]
    exact tendsto_inv_atTop_zero.comp h
  cases out
  · cases q₀ with
    | none => simpa [home] using hi _ (B.far rfl)
    | some w =>
      obtain ⟨_,hw,h,_⟩ := B.fixed w rfl
      exact h.inv₀ (norm_pos_iff.mp (zero_lt_one.trans hw))
  exact hi _ hr

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J : Set Z} {y : α → Z} {z : α → ℂ} {p : Z} {a : ℂ}

omit [NormedSpace ℂ Z] in
lemma args (out : Bool) (hy : Tendsto y l (𝓝 p)) (hz : Tendsto z l (𝓝 a)) :
    Tendsto (fun i => Scene.args out s (y i) (q (v i)) (Q (v i)) (home (v i) out) (z i)) l (𝓝 (p,0,1,a)) := by
  cases out
  · exact hy.prodMk_nhds (B.slow.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hz))
  exact hy.prodMk_nhds (B.slow.prodMk_nhds (B.stretch.prodMk_nhds hz))

lemma fn (H : Row J d s) (hq : ∀ᶠ i in l,q (v i)∈(half (e i) d).region) (hp : p∈J)
    (hJ : ∀ᶠ i in l,y i∈J) (hy : Tendsto y l (𝓝 p)) :
    Tendsto (fun i => H.fn (e i) 0 (q (v i),y i)) l (𝓝 (H.cread false e₀ q₀ p)) := by
  cases q₀ with
  | none => exact H.fixed_limit 0 hq hJ (B.far rfl) hy hp
  | some w =>
    obtain ⟨hw,_,ht,he⟩ := B.fixed w rfl
    have hf := (H.hol e₀ 0 (w,p) ⟨hw,hp⟩).continuousAt.tendsto.comp (ht.prodMk_nhds hy)
    exact hf.congr' (he.mono (fun i hi => by simp [hi]))

end Focus
end Hilbert16.Interior.Contour

