import ColdStartV13.VisitFreshAutonomy
import ColdStartV13.GainSkewFlow

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Topology
namespace ColdStartV13.VisitFreshSkewOrbit

open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainSkewScalar ColdStartV13.GainSkewRegularity
open ColdStartV13.GainLinearGrowthFlow ColdStartV13.GainSkewC1
open ColdStartV13.ForceMixing ColdStartV13.VisitFreshAutonomy
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Jointly selects the actual scalar gain chart, autonomous skew clock,
invariant Gaussian tape and commuting spatial/time derivatives for both
companion readouts. No autonomy equation on an unspecified flow is assumed. -/
theorem physical_orbit {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (x : E) (δ : ℝ) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    ∃ A : E×E→ℝ→E, ∃ φ : E≃E, (∀ w, φ w = A (x,w) s) ∧
      (∀ p, A p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (A p)
        (-r • axisForce μ F r p.1 t (A p t)) (Icc 0 s) t) ∧
      let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) s) x))
      let Q := fun w => axisForce μ F r x s (φ w)
      let Q₀ := meanForce μ F r x
      let V := fun p : E×E=>δ • (M p.1 p.2,Q₀-Q p.1)
      ContDiff ℝ 2 φ ∧ ContDiff ℝ 1 V ∧
      (∀ g : E×E→ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∫ p,fderiv ℝ g p (V p) ∂Γ=0) ∧
      ∃ Ψ : ℝ→(E×E)→E×E, (∀ z,Ψ 0 z=z) ∧
        ContinuousOn (fun p : ℝ×(E×E)=>Ψ p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ) ∧
        ∀ t∈Icc (0:ℝ) 1, (Γ.map (Ψ t)=Γ) ∧ ContDiff ℝ 1 (Ψ t) ∧
          ∀ z, HasDerivAt (fun u=>Ψ u z) (V (Ψ t z)) t ∧
            fderiv ℝ (Ψ t) z (V z)=V (Ψ t z) := by
  intro F μ Γ
  obtain ⟨A,hA,_,⟨K,hK⟩,hφ⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  obtain ⟨φ,hφA,hφC,_,_,_,hField⟩ := hφ s (right_mem_Icc.mpr hs.le) x
  let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) s) x))
  let Q := fun w => axisForce μ F r x s (φ w)
  let Q₀ := meanForce μ F r x
  let V := fun p : E×E => δ • (M p.1 p.2,Q₀-Q p.1)
  have hVeq (p : E×E) : V p = δ • (M p.1 p.2,-(Q p.1-Q₀)) := by
    rw [neg_sub]
  have hV₀ : (V : E×E→E×E) = fun p => δ • (M p.1 p.2,-(Q p.1-Q₀)) :=
    funext hVeq
  obtain ⟨hv₀,hStat₀⟩ := hField δ
  have hv : ContDiff ℝ 1 V := by rw [hV₀]; exact hv₀
  have hStat : ∀ ψ : E×E→ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ p, fderiv ℝ ψ p (V p) ∂Γ) = 0 := by
    apply weak_stationarity_C1 Γ V hv.continuous
    intro ψ hψ hψs
    rw [hV₀]
    exact hStat₀ ψ hψ hψs
  obtain ⟨C,B,hCB⟩ := v13_scalar_skew_linear_growth hk ha hr hr1 hU hsc hLip x₀ hmode
    hs hs1 A hA K (hK s (right_mem_Icc.mpr hs.le)) x φ hφA
  let d : ℝ≥0 := ⟨|δ|,abs_nonneg _⟩
  have hB (p : E×E) : ‖V p‖ ≤ (↑(d*C):ℝ)*‖p‖+↑(d*B) := by
    rw [hVeq,NNReal.coe_mul,NNReal.coe_mul]
    refine (hCB δ p).trans_eq ?_
    change |δ| * ((C:ℝ)*‖p‖+B) = (|δ| * (C:ℝ))*‖p‖+|δ| * (B:ℝ)
    ring
  obtain ⟨e,_,he,heC,heI⟩ := autonomous_linear_growth_characteristics V hv
    (d*C) (d*B) hB (a:=(-1:ℝ)) (b:=2) (by norm_num)
  let Ψ := fun (t : ℝ) (z : E×E) => e t ((e 0).symm z)
  have hIn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t ∈ Ioo (-1:ℝ) 2 := by
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hΨder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : E×E) :
      HasDerivAt (fun u => Ψ u z) (V (Ψ t z)) t := by
    have hh := hIn t ht
    exact (he ((e 0).symm z) t (Ioo_subset_Icc_self hh)).hasDerivAt (Icc_mem_nhds hh.1 hh.2)
  have hPres (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Measure.map (Ψ t) Γ = Γ := by
    have heD (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 2) (z : E×E) :
        HasDerivAt (fun b => e b z) (V (e u z)) u :=
      (he z u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    exact measure_preserving_of_stationary_characteristics Γ V hStat _ isOpen_Ioo
      (convex_Ioo _ _).isPreconnected e heC heI heD 0 t (by norm_num) (hIn t ht)
  have hΨ₀ (z : E×E) : Ψ 0 z = z := (e 0).apply_symm_apply z
  have hsp {e' : ℝ→(E×E)→E×E}
      (hc : ContDiffOn ℝ 1 (fun p : ℝ×(E×E)=> e' p.1 p.2) (Ioo (-1:ℝ) 2 ×ˢ univ))
      (u : ℝ) (hu : u∈Ioo (-1:ℝ) 2) : ContDiff ℝ 1 (e' u) := by
    rw [contDiff_iff_contDiffAt]
    intro w
    have hp : (u,w)∈(Ioo (-1:ℝ) 2 ×ˢ univ : Set (ℝ×(E×E))) := ⟨hu,mem_univ _⟩
    have h := (hc (u,w) hp).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    have hh : ContDiffAt ℝ 1 (fun z : E×E=>(u,z)) w := (contDiff_const.prodMk contDiff_id).contDiffAt
    exact h.comp w hh
  have hΨC (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ContDiff ℝ 1 (Ψ t) :=
    (hsp (e':=fun u=>e u) heC t (hIn t ht)).comp (hsp (e':=fun u=>(e u).symm) heI 0 (by constructor <;> norm_num))
  have hder (t : ℝ) (ht : t∈Ioo (-1:ℝ) 2) (z : E×E) : HasDerivAt (fun u=>Ψ u z) (V (Ψ t z)) t :=
    (he ((e 0).symm z) t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hiC := (hsp (e':=fun u=>(e u).symm) heI 0 (by constructor <;> norm_num)).continuous
  have hJ : ContinuousOn (fun p : ℝ×(E×E)=>Ψ p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ) := by
    let B := fun p : ℝ×(E×E)=>(p.1,(e 0).symm p.2)
    have hc : Continuous B := continuous_fst.prodMk (hiC.comp continuous_snd)
    exact heC.continuousOn.comp hc.continuousOn (fun p hp=>⟨hIn p.1 hp.1,mem_univ _⟩)
  refine ⟨A,φ,hφA,hA,hφC,hv,hStat,Ψ,hΨ₀,hJ,fun t ht=>⟨hPres t ht,hΨC t ht,fun z=>?_⟩⟩
  exact ⟨hΨder t ht z,commutes V hv Ψ hΨ₀ hder t ht ((hΨC t ht).differentiable one_ne_zero) z⟩
#print axioms physical_orbit
end
end ColdStartV13.VisitFreshSkewOrbit
