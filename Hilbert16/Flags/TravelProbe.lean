module

public import Hilbert16.Flags.TerminalProbe

@[expose] public section

/-! The terminal comparison can be prescribed before proving equality
of the two lateral coefficient germs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}


variable {T W X} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [m.NeBot]
    {f₀ g₀ : β × ℂ → ℂ} {μ : Fin (n+1) → ℝ} {c : Bool → ℂ}

theorem Reads.test {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Bool → Y → ℂ}
    (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hc : T.Similar W) (hw : T.Weights W) (hr : T.Selections W R)
    (hp : T.TerminalProbe f₀ g₀)
    (hg : ∀ σ : Bool,T.Lateral (((Tree.pair g).root ∘ X 0+f₀)*g₀) (if σ then 1 else -1) (c σ))
    (hv : Tree.Lead J D v g d) (hμ : ∀ u, μ (down hq u) = ofLex v u)
    (hy : T.Passable R (top hq) k w G) :
    c true = c false ∧
      Tendsto ((products W μ (top hq) * G + f₀) * g₀) (T.points (k+d) (T.core (top hq) 1)) (𝓝 (c true)) := by
  induction q generalizing w d k G with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := lead_pair hv
      have hs : μ 0 = s := hμ 0
      have hb := hm.cut hl hf hk ho hc hz
      have hu (σ : Bool) : T.Lateral ((Moving.child R w s+f₀)*g₀) (if σ then 1 else -1) (c σ) := by
        rw [hm.child,he]
        exact hg σ
      let a := k+3*(Tree.budget S s).card
      have hh := hy.later (show k ≤ a by unfold a; omega)
      have hi := hh.weight_pass (hy.isolate_weight hb hr hw)
      have ht := hp.boundary (fun ε hε => hh.withWeight hw hε s) hi (hu true) (hu false)
      change c true = c false ∧ Tendsto ((products W μ 0 * G + f₀) * g₀) _ _
      rw [products_zero,hs,show k+(3*(Tree.budget S s).card+1+0) = a+1 by unfold a;omega]
      exact ht
  | succ q ih =>
    cases hv with
    | @step j V H S s v F e hz hv =>
      have hi : top hq ≠ 0 := by intro h; have h := congrArg Fin.val h; change q+1=0 at h; omega
      have hs : μ (top hq) = s := by simpa [down_zero,Exponent.cons] using hμ 0
      have hu : ∀ u : Fin (q+1), μ (down ((Nat.le_succ _).trans hq) u) = ofLex v u := by
        intro u
        simpa [down_succ,Exponent.cons] using hμ u.succ
      have hb := hm.cut hl hf hk ho hc hz
      obtain ⟨ε,hε,hg'⟩ := ((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and
        (hy.follow_weight hi hb hr hw)).exists
      obtain ⟨h₁,h₂⟩ := ih (hm.next s) (hl.2 s) (hf.2.1 s) hv hu hg'
      rw [show k+(3*(Tree.budget S s).card+1+e)=k+3*(Tree.budget S s).card+1+e by omega,
        products_next W μ hi,hs,mul_assoc]
      refine ⟨h₁,(h₂.mono_left (T.inner hi _)).congr' ?_⟩
      filter_upwards [T.here _ _] with x hx
      have he : T.blend (top hq) ε x = 1 :=
        ((T.D x.1).blend_unit hε ((T.back _ _).trans_le hx.2) hx.1).eq_of_nhds
      simp only [Pi.mul_apply,Pi.add_apply,T.patch_inner he]
      rfl

theorem Travel.test {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Bool → Y → ℂ}
    (hf : T.Travel W X D le_rfl) (hl : D.Legal J)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hc : T.Similar W) (hw : T.Weights W)
    (hr : T.Selections W (journey X J D)) (hp : T.TerminalProbe f₀ g₀)
    (hg : ∀ σ : Bool,T.Lateral (((Tree.pair g).root ∘ X 0+f₀)*g₀) (if σ then 1 else -1) (c σ))
    (hv : Tree.Lead J D v g d) :
    c true = c false ∧
      Tendsto ((products W (coefficients v) (Fin.last n) * (D.root ∘ X (n+1)) + f₀) * g₀)
        (T.points d (T.core (Fin.last n) 1)) (𝓝 (c true)) := by
  have hh := reads_journey X J D
  have hb : T.Passable (journey X J D) (Fin.last n) 0 [] (D.root ∘ X (n+1)) :=
    ⟨by simp,.of_forall fun _ => trivial,hf.1.whole,.of_forall fun _ _ _ _ => congrFun hh.root.symm _⟩
  have hμ (u) : coefficients v (down le_rfl u) = ofLex v u := by
    change ofLex v (u.rev.rev) = _
    rw [Fin.rev_rev]
  have ht := hh.test hl hf hk ho hc hw hr hp hg hv hμ hb
  rw [Nat.zero_add] at ht
  exact ht

end Hilbert16.Flags.Layout.Moving
