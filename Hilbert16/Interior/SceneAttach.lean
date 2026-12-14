module

public import Hilbert16.Interior.SceneAffineLabel

@[expose] public section

/-! # Attaching one bounded parameter to the profiles -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Affine
open Diagonal

variable {Q : Type} {m n : ℕ}

def attach (w : W Q m n) (s : ℝ) : W (Q × ℝ) m n := (((w.1.1,s),w.1.2),w.2)
def detach (w : W (Q × ℝ) m n) : W Q m n := ((w.1.1.1,w.1.2),w.2)
def linked (F : W Q m n → ℝ) (w : W (Q × ℝ) m n) := w.1.1.2*F (detach w)

theorem attach_current (u : Fin m → ℚ) (r β : Fin n → ℚ) (a : W Q m n) (s t v : ℝ) :
    current u r β (attach a s) t v = attach (current u r β a t v) s := rfl

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] {p : Q} {F : W Q m n → ℝ} {s : ℝ}

theorem analytic_linked (h : AnalyticAt ℝ F ((p,0),0)) :
    AnalyticAt ℝ (linked F) (((p,s),0),0) := by
  let w := ((((p,s),0),0) : W (Q × ℝ) m n)
  have hg := analyticAt_fst.comp (analyticAt_fst (𝕜 := ℝ) (p := w))
  exact (analyticAt_snd.comp hg).mul (h.comp_of_eq
    (((analyticAt_fst.comp hg).prod (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd) rfl)

omit [NormedSpace ℝ Q] in
theorem attach_limit {α : Type} {L : Filter α} {f : α → W Q m n} {g : α → ℝ}
    (hf : Tendsto f L (𝓝 ((p,0),0))) (hg : Tendsto g L (𝓝 s)) :
    Tendsto (fun x => attach (f x) (g x)) L (𝓝 (((p,s),0),0)) :=
  ((hf.fst_nhds.fst_nhds.prodMk_nhds hg).prodMk_nhds hf.fst_nhds.snd_nhds).prodMk_nhds hf.snd_nhds

end Hilbert16.Interior.Scene.Affine

