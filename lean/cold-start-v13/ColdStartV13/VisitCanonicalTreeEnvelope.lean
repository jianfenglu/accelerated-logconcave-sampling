import ColdStartV13.VisitCanonicalAuxiliary
import ColdStartV13.VisitScheduledAccuracy
import ColdStartV13.VisitErrorWeights

/-! Uniform accumulation on the real auxiliary output tree, with the
same raw and canonical child states at each vertex. No counting factor
arises: the copied-output mass is one and the scale is inherited. -/
namespace ColdStartV13.VisitCanonicalTreeEnvelope

open MeasureTheory
open ColdStartV13.VisitCanonicalAuxiliary ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitGrid ColdStartV13.VisitScales ColdStartV13.VisitRecursiveGaussian
open ColdStartV13.VisitErrorWeights ColdStartV13.VisitAuxiliaryContraction
open ColdStartV13.VisitCoefficients ColdStartV13.VisitScheduledAccuracy
open ColdStartV13.VisitWeightedMaximum ColdStartV13.VisitCoupledRMS ColdStartV13.VisitRMS
open scoped BigOperators ENNReal

noncomputable section

variable {A K s d n k : ℕ} {cfg : Config (s*A) d}
variable {Ω : Type*} [MeasurableSpace Ω]

def weight (q : ℝ) (k : ℕ) (cfg : Config (s*A) d) : ℝ :=
  outputs q k (cfg.row.radius*cfg.row.speed)

private theorem axes_pos (P : Parameters A K s d) : 1≤s*A :=
  Nat.mul_pos (by have h := Precision.exponent_ge_four P.grid P.dyadic; omega)
    (by have h := P.large; omega)

private theorem output_mass_one {p : ℕ} (hp : 1≤p) :
    ∑ i : Clock p, outputWeight p i=1 := by
  unfold outputWeight
  rw [Fin.sum_univ_eq_sum_range]
  change ∑ i ∈ Finset.range ((2^p)^2+1), Quadrature.clenshawCurtis (gridN p) i=1
  rw [← order_gridN p hp]
  exact Quadrature.weight_mass_one _ _

theorem output_weight_eq (P : Parameters A K s d) (live : Live A K s d n cfg)
    (i : Clock (s*A)) :
    weight (Precision.q A K) k (outTarget (A:=A) (K:=K) cfg i) =
      weight (Precision.q A K) (k+1) cfg := by
  let q := Precision.q A K
  let R₀ := R q (cfg.row.radius*cfg.row.speed)
  obtain ⟨hr,hr1,hδ,hτ,hR,_,hR1,hL⟩ := live_geometry live P.large P.grid P.dyadic P.cutoff
  have hβ := (out_copy (axes_pos P) i hR hR1 (Precision.bits A K s)).1
  change outputs q k (cfg.row.radius*scale (s*A) R₀ (Precision.bits A K s) (outIndex i)*cfg.row.speed) =
    outputs q (k+1) (cfg.row.radius*cfg.row.speed)
  rw [hβ,outputs_add q k 1,outputs_succ,outputs_zero]
  congr 1
  unfold VisitScales.U
  change cfg.row.radius * R₀ * cfg.row.speed = cfg.row.radius * cfg.row.speed * R₀
  ring

theorem weight_floor (P : Parameters A K s d) (live : Live A K s d n cfg)
    (hDepth : n+k+1=K/2) :
    (Precision.q A K)^(K-2)/4 ≤ weight (Precision.q A K) k cfg := by
  let V := fixed_parameters P.large P.grid P.dyadic P.cutoff
  obtain ⟨hq,hq2⟩ := V.q_range
  have h4 := Precision.four_dvd P.grid P.dyadic
  have h2 : 2 ∣ K := dvd_trans (by decide : 2 ∣ 4) h4
  have hn : K/2-1-n=k := by omega
  have h := visit_weight_floor hq hq2 h2 (by omega : n<K/2)
    (live.ready V (by have h := P.large; omega)).current.shape
  rwa [hn] at h

/-- The actual raw visit minus the canonical comparison in physical
units. This definition is shared by leaves and internal vertices. -/
def nodeError (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+k+1=K/2)
    (grad : Vec d→Vec d) (states : Ω→State cfg) (ω : Ω) : Space d :=
  let z := states ω
  (WithLp.toLp 2 ((visit (Precision.q A K) (Precision.bits A K s) grad z.noise k z.raw).value) : Space d) -
    canonicalReturn P k live hDepth z.comparison z.replay

omit [MeasurableSpace Ω] in
theorem nodeError_terminal (P : Parameters A K s d) (live : Live A K s d n cfg)
    (hDepth : n+0+1=K/2) (grad : Vec d→Vec d) (states : Ω→State cfg) (ω : Ω) :
    nodeError P 0 live hDepth grad states ω =
      (WithLp.toLp 2 (grad (states ω).raw.row.center) : Space d)-
      force P cfg (states ω).comparison := by
  simp [nodeError,canonical_terminal,visit,(states ω).auxiliary]

private theorem lip_comp_finite {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω→Space d}
    {f : Space d→Space d} {L : NNReal} (hf : LipschitzWith L f)
    (hX : MemLp X 2 μ) : MemLp (f ∘ X) 2 μ := by
  let g := fun x => f x-f 0
  have hg : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [g,dist_sub_right]
    exact hf.dist_le_mul x y
  have hp := hg.comp_memLp (sub_self _) hX
  have h := hp.add (memLp_const (f 0) : MemLp (fun _ : Ω => f 0) 2 μ)
  have he : (g ∘ X)+(fun _ : Ω => f 0)=f ∘ X := by
    funext ω
    simp [g]
  rwa [he] at h

theorem terminal_memLp_of_center_memLp {μ : Measure Ω} [IsFiniteMeasure μ]
    (P : Parameters A K s d) (live : Live A K s d n cfg) (hDepth : n+0+1=K/2)
    (grad : Vec d→Vec d) (states : Ω→State cfg) {a : NNReal}
    (hGrad : LipschitzWith a (fun x : Space d => (WithLp.toLp 2 (grad x.ofLp) : Space d)))
    (hRaw : MemLp (fun ω => (WithLp.toLp 2 (states ω).raw.row.center : Space d)) 2 μ)
    (hSigned : MemLp (fun ω => (states ω).comparison.1) 2 μ) :
    MemLp (nodeError P 0 live hDepth grad states) 2 μ := by
  obtain ⟨hr,hr1,_,_,_,_,_,_⟩ := live_geometry live P.large P.grid P.dyadic P.cutoff
  have ha : 0<Precision.a A K := Precision.a_pos (by have h := P.grid; omega)
  let b : NNReal := ⟨Precision.a A K,ha.le⟩
  have hForce : LipschitzWith b (P.prior.force A K cfg.row.radius) :=
    GainActualForwardClock.actual_meanForce_lipschitz P.prior.kappa_ge ha P.prior.differentiable
      P.prior.stronglyConvex P.prior.gradientLip P.prior.mode P.prior.mode_min cfg.row.radius hr hr1
  have h := (lip_comp_finite hGrad hRaw).sub (lip_comp_finite hForce hSigned)
  rw [show nodeError P 0 live hDepth grad states = (fun ω =>
    (WithLp.toLp 2 (grad (states ω).raw.row.center) : Space d)-force P cfg (states ω).comparison) from
      funext (nodeError_terminal P live hDepth grad states)]
  exact h

/-- Leaf on the actual output path specified by the finite clock word.
Both calls follow the same addresses, and no maximum over a stochastic
sample is taken. -/
def leafError (P : Parameters A K s d) (grad : Vec d→Vec d) :
    ∀ (k n : ℕ) (cfg : Config (s*A) d) (_live : Live A K s d n cfg)
      (_hDepth : n+k+1=K/2) (_states : Ω→State cfg), (Fin k→Clock (s*A)) → Ω→Space d
  | 0,_,_,live,hDepth,states,_ => nodeError P 0 live hDepth grad states
  | k+1,_,cfg,live,hDepth,states,w =>
    leafError P grad k _ (outTarget (A:=A) (K:=K) cfg (w 0))
      (Live.output live 0 0 (w 0) (by omega)) (by omega)
      (fun ω => (states ω).output P live hDepth grad (w 0)) (Fin.tail w)

/-- Quantitative local clock fits at the literal output descendants,
which may be supplied by the midpoint-prefix fit. The analytic gap is
exposed here rather than replaced by an oracle for a fitted return. -/
def AllClocks (μ : Measure Ω) (P : Parameters A K s d) (grad : Vec d→Vec d) :
    ∀ (k n : ℕ) (cfg : Config (s*A) d) (_live : Live A K s d n cfg)
      (_hDepth : n+k+1=K/2), (Ω→State cfg) → Prop
  | 0,_,_,_,_,_ => True
  | k+1,_,cfg,live,hDepth,states =>
    let D := instantiate P live hDepth grad states
    MemLp (clockDefect D) 2 μ ∧
    rms μ (clockDefect D)≤cfg.row.speed*(Precision.ε₀ A K)^8 ∧
    ∀ i : Clock (s*A), AllClocks μ P grad k _ (outTarget (A:=A) (K:=K) cfg i)
      (Live.output live 0 0 i (by omega)) (by omega)
      (fun ω => (states ω).output P live hDepth grad i)

/-- Exact tree summation using any common verified leaf RMS envelope.
There is no exponential multiplicity and no loss from conditioning. -/
theorem actual_tree_envelope (μ : Measure Ω) (P : Parameters A K s d)
    (grad : Vec d→Vec d) (B : ℝ) :
    ∀ (k n : ℕ) (cfg : Config (s*A) d) (live : Live A K s d n cfg)
      (hDepth : n+k+1=K/2) (states : Ω→State cfg),
      AllClocks μ P grad k n cfg live hDepth states →
      (∀ w, MemLp (leafError P grad k n cfg live hDepth states w) 2 μ ∧
        rms μ (leafError P grad k n cfg live hDepth states w)≤B) →
      MemLp (nodeError P k live hDepth grad states) 2 μ ∧
      rms μ (nodeError P k live hDepth grad states) ≤
        B+weight (Precision.q A K) k cfg*((k:ℝ)*(Precision.q A K)^K)
  | 0,_,_,_,_,_,_,hLeaf => by simpa [leafError] using hLeaf (fun _ => 0)
  | k+1,n,cfg,live,hDepth,states,hFit,hLeaf => by
    let q := Precision.q A K
    let e := Precision.ε₀ A K
    let b := weight q (k+1) cfg
    let D := instantiate P live hDepth grad states
    have hFit' : MemLp (clockDefect D) 2 μ ∧ rms μ (clockDefect D)≤D.δ*e^8 ∧
        ∀ i : Clock (s*A), AllClocks μ P grad k (n+1) (outTarget (A:=A) (K:=K) cfg i)
          (Live.output live 0 0 i (by omega)) (by omega)
          (fun ω => (states ω).output P live hDepth grad i) := hFit
    have hChild (i : Clock (s*A)) :
        MemLp (childError D i) 2 μ ∧ rms μ (childError D i) ≤ B+b*((k:ℝ)*q^K) := by
      let c := outTarget (A:=A) (K:=K) cfg i
      let lc := Live.output live 0 0 i (by omega : n+1<K/2)
      let hc : n+1+k+1=K/2 := by omega
      let u := fun ω => (states ω).output P live hDepth grad i
      have hLeaves (w : Fin k→Clock (s*A)) :
          MemLp (leafError P grad k (n+1) c lc hc u w) 2 μ ∧
          rms μ (leafError P grad k (n+1) c lc hc u w)≤B := by
        have hEq : leafError P grad (k+1) n cfg live hDepth states (Fin.cons i w) =
            leafError P grad k (n+1) c lc hc u w := by
          simp only [leafError,Fin.tail_cons]
          exact congrArg (fun j : Clock (s*A) =>
            leafError P grad k (n+1) (outTarget (A:=A) (K:=K) cfg j)
              (Live.output live 0 0 j (by omega)) hc
              (fun ω => (states ω).output P live hDepth grad j) w) (Fin.cons_zero (α:=fun _ : Fin (k+1) => Clock (s*A)) i w)
        rw [← hEq]
        exact hLeaf (Fin.cons i w)
      have hC := actual_tree_envelope μ P grad B k (n+1) c lc hc u (hFit'.2.2 i) hLeaves
      have hCom : childError D i=nodeError P k lc hc grad u :=
        funext (installed_child_error P live hDepth grad states i)
      rw [hCom]
      have hb : weight q k c=b := output_weight_eq P live i
      have hB := hC.2
      change rms μ (nodeError P k lc hc grad u) ≤ B+weight q k c*((k:ℝ)*q^K) at hB
      rw [hb] at hB
      exact ⟨hC.1,hB⟩
    have hs := (live_geometry live P.large P.grid P.dyadic P.cutoff).2.2.1
    have hδ : 0<D.δ := by change 0<cfg.row.speed; linarith
    obtain ⟨hMem,hR⟩ := source_return_scheduled μ D hδ e (fun i => (hChild i).1) hFit'.1 hFit'.2.1
    have hEq : returnError D=nodeError P (k+1) live hDepth grad states :=
      funext (installed_return_error P live hDepth grad states)
    rw [hEq] at hMem hR
    refine ⟨hMem,hR.trans ?_⟩
    have hSum : (∑ i : Clock (s*A), outputWeight (s*A) i*rms μ (childError D i))≤B+b*((k:ℝ)*q^K) := by
      calc
        _ ≤ ∑ i : Clock (s*A), outputWeight (s*A) i*(B+b*((k:ℝ)*q^K)) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hChild i).2
            (Quadrature.clenshawCurtis_bounds _ _).1.le)
        _ = _ := by rw [← Finset.sum_mul,output_mass_one (axes_pos P),one_mul]
    let V := fixed_parameters P.large P.grid P.dyadic P.cutoff
    have hSpend : e^8≤b*q^K := clock_residual_weighted V.q_range.1 V.q_range.2
      (by have h := P.grid; omega) (Precision.four_dvd P.grid P.dyadic)
      rfl (weight_floor P live hDepth)
    change (∑ i : Clock (s*A), outputWeight (s*A) i*rms μ (childError D i))+e^8 ≤
      B+b*(((k+1:ℕ):ℝ)*q^K)
    exact (add_le_add hSum hSpend).trans_eq (by push_cast; ring)

/-- Use the maximum of the actual leaf RMS values, not an extra
uniform analytic bound. Independently proving the terminal force
bounds can later control this concrete finite maximum. -/
theorem actual_tree_from_leaf_max (μ : Measure Ω) (P : Parameters A K s d)
    (grad : Vec d→Vec d) (live : Live A K s d n cfg) (hDepth : n+k+1=K/2)
    (states : Ω→State cfg) (hFit : AllClocks μ P grad k n cfg live hDepth states)
    (hMem : ∀ w, MemLp (leafError P grad k n cfg live hDepth states w) 2 μ) :
    let b := weight (Precision.q A K) k cfg
    let B := terminalMaximum (fun _ : Fin k→Clock (s*A) => (1:ℝ))
      (fun w => rms μ (leafError P grad k n cfg live hDepth states w))
    MemLp (nodeError P k live hDepth grad states) 2 μ ∧
    rms μ (nodeError P k live hDepth grad states)≤
      B+b*((k:ℝ)*(Precision.q A K)^K) := by
  intro b B
  apply actual_tree_envelope μ P grad B k n cfg live hDepth states hFit
  intro w
  refine ⟨hMem w,?_⟩
  simpa only [div_one] using terminalMaximum_ge (fun _ : Fin k→Clock (s*A) => (1:ℝ))
    (fun z => rms μ (leafError P grad k n cfg live hDepth states z)) w

end
end ColdStartV13.VisitCanonicalTreeEnvelope

#print axioms ColdStartV13.VisitCanonicalTreeEnvelope.output_weight_eq
#print axioms ColdStartV13.VisitCanonicalTreeEnvelope.actual_tree_envelope
#print axioms ColdStartV13.VisitCanonicalTreeEnvelope.actual_tree_from_leaf_max
#print axioms ColdStartV13.VisitCanonicalTreeEnvelope.terminal_memLp_of_center_memLp
