import ColdStartV13.FreshCubeResidual
import ColdStartV13.PrecisionTail

/-! Transfer pure Banach derivative bounds through the actual six
primitive reads. Only continuity on the closed parameter cube is
required; no extension or uniform noise-wise estimate is assumed. -/
namespace ColdStartV13.FreshPrimitiveFit

open Set MeasureTheory
open ColdStartV13.Precision ColdStartV13.FreshClockPrecision ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.FreshReadoutAlgebra ColdStartV13.FreshCubeResidual
open scoped BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem Qcube_cont (p : ℕ) (F : ℝ→ℝ→ℝ→V) :
    Continuous (fun z : ℝ×ℝ×ℝ => Qcube p F z.1 z.2.1 z.2.2) := by
  unfold Qcube interpolateCube interpolateUV interpolate gridRead mode
  fun_prop

omit [CompleteSpace V] in
private theorem QcubeZ_cont (p : ℕ) (F : ℝ→ℝ→ℝ→V) :
    Continuous (fun z : ℝ×ℝ×ℝ => QcubeZ p F z.1 z.2.1 z.2.2) := by
  unfold QcubeZ interpolateCubeSlopeZ interpolateSlope interpolateUV interpolate gridRead modeSlope mode
  fun_prop

omit [CompleteSpace V] in
private theorem parametric_integral_square {F : ℝ→ℝ→V}
    (hF : ContinuousOn (Function.uncurry F) (unit×ˢ unit)) :
    ContinuousOn (fun x => ∫ y in (0:ℝ)..1, F x y) unit := by
  let C := fun x : ℝ => max 0 (min 1 x)
  have hC : Continuous C := continuous_const.max (continuous_const.min continuous_id)
  have hCmem (x : ℝ) : C x∈unit := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hCid (x : ℝ) (hx : x∈unit) : C x=x := by
    change max 0 (min 1 x)=x
    rw [min_eq_right hx.2,max_eq_right hx.1]
  let G := fun x y => F (C x) (C y)
  have hG : Continuous (Function.uncurry G) := hF.comp_continuous
    ((hC.comp continuous_fst).prodMk (hC.comp continuous_snd))
    (fun xy => ⟨hCmem xy.1,hCmem xy.2⟩)
  have h := continuous_parametric_integral_of_continuous (μ:=volume) hG (isCompact_Icc (a := (0:ℝ)) (b := 1))
  apply h.continuousOn.congr
  intro x hx
  change (∫ y in (0:ℝ)..1, F x y) = ∫ y in (Icc (0:ℝ) 1), G x y
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  change F x y=F (C x) (C y)
  rw [hCid x hx,hCid y (Ioc_subset_Icc_self hy)]

omit [CompleteSpace V] in
private theorem interval_gap {f g : ℝ→V} {a b D : ℝ}
    (ha : a∈unit) (hb : b∈unit) (hD : 0≤D)
    (hf : ContinuousOn f unit) (hg : ContinuousOn g unit)
    (he : ∀ x∈unit, ‖f x-g x‖≤D) :
    ‖(∫ x in a..b, f x)-(∫ x in a..b, g x)‖≤D := by
  have hI : uIcc a b ⊆ unit := by
    intro x hx
    exact ⟨(le_min ha.1 hb.1).trans hx.1,hx.2.trans (max_le ha.2 hb.2)⟩
  rw [← intervalIntegral.integral_sub ((hf.mono hI).intervalIntegrable)
    ((hg.mono hI).intervalIntegrable)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x=>f x-g x) (a:=a) (b:=b) (C:=D)
    (fun x hx => he x (hI (uIoc_subset_uIcc hx)))
  have hab : |b-a|≤1 := abs_le.mpr ⟨by linarith only [hb.1,ha.2],by linarith only [ha.1,hb.2]⟩
  exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hab hD)

omit [CompleteSpace V] in
private theorem weighted_gap {f g : ℝ→V} {w : ℝ→ℝ} {a b D L : ℝ}
    (ha : a∈unit) (hb : b∈unit) (hD : 0≤D) (hL : 0≤L)
    (hf : ContinuousOn f unit) (hg : ContinuousOn g unit) (hw : Continuous w)
    (hW : ∀ x∈unit, |w x|≤L) (he : ∀ x∈unit, ‖f x-g x‖≤D) :
    ‖(∫ x in a..b, w x • f x)-(∫ x in a..b, w x • g x)‖≤L*D := by
  apply interval_gap ha hb (by positivity) (hw.continuousOn.smul hf) (hw.continuousOn.smul hg)
  intro x hx
  change ‖w x • f x-w x • g x‖≤_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (hW x hx) (he x hx) (norm_nonneg _) hL

set_option maxHeartbeats 850000 in
omit [CompleteSpace V] in
/-- All six primitive fit errors after two weighted integrations,
where applicable. The dot on the source gain weighting contributes
exactly one factor L, not an extra clock derivative. -/
theorem primitive_gaps (p : ℕ) (R L D : ℝ) (F Fz : ℝ→ℝ→ℝ→V)
    (hF : ContinuousOn (fun z : ℝ×ℝ×ℝ => F z.1 z.2.1 z.2.2) (unit×ˢ unit×ˢ unit))
    (hFz : ContinuousOn (fun z : ℝ×ℝ×ℝ => Fz z.1 z.2.1 z.2.2) (unit×ˢ unit×ˢ unit))
    (hα : (2^p:ℕ)*alpha p R≤L) (hL : 0≤L) (hD : 0≤D)
    (hFit : ∀ u∈unit, ∀ v∈unit, ∀ z∈unit,
      ‖Qcube p F u v z-F u v z‖≤D ∧ ‖QcubeZ p F u v z-Fz u v z‖≤D)
    {u v z : ℝ} (hu : u∈unit) (hv : v∈unit) (hz : z∈unit) :
    let P := primitives p R (Qcube p F) (QcubeZ p F) u v z
    let Q := primitives p R F Fz u v z
    ‖P.d₀-Q.d₀‖≤L*D ∧ ‖P.d₁-Q.d₁‖≤L*D ∧ ‖P.dv-Q.dv‖≤L*D ∧
    ‖P.du-Q.du‖≤L*D ∧ ‖P.gd-Q.gd‖≤2*D ∧ ‖P.zv-Q.zv‖≤2*D := by
  intro P Q
  have h₀ : (0:ℝ)∈unit := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ)∈unit := ⟨zero_le_one,le_rfl⟩
  have hhalf : (1/2:ℝ)∈unit := ⟨by norm_num,by norm_num⟩
  have hV (u' z' : ℝ) (hu' : u'∈unit) (hz' : z'∈unit) :
      ContinuousOn (fun y => F u' y z') unit :=
    hF.comp (by fun_prop : ContinuousOn (fun y : ℝ => (u',y,z')) unit) (fun y hy => ⟨hu',hy,hz'⟩)
  have hU (v' z' : ℝ) (hv' : v'∈unit) (hz' : z'∈unit) :
      ContinuousOn (fun y => F y v' z') unit :=
    hF.comp (by fun_prop : ContinuousOn (fun y : ℝ => (y,v',z')) unit) (fun y hy => ⟨hy,hv',hz'⟩)
  have hZ (u' v' : ℝ) (hu' : u'∈unit) (hv' : v'∈unit) :
      ContinuousOn (fun y => F u' v' y) unit :=
    hF.comp (by fun_prop : ContinuousOn (fun y : ℝ => (u',v',y)) unit) (fun y hy => ⟨hu',hv',hy⟩)
  have hW := grade_cont p R
  have hWb (y : ℝ) (hy : y∈unit) := grade_bound hα hy
  have hPrim (u' v' z' : ℝ) (hu' : u'∈unit) (hv' : v'∈unit) (hz' : z'∈unit) :
      ‖(∫ y in (0:ℝ)..v', gradeWeight p R y • Qcube p F u' y z')-
        (∫ y in (0:ℝ)..v', gradeWeight p R y • F u' y z')‖≤L*D :=
    weighted_gap h₀ hv' hD hL
      (((Qcube_cont p F).comp (by fun_prop : Continuous (fun y : ℝ => (u',y,z')))).continuousOn)
      (hV u' z' hu' hz') hW hWb (fun y hy => (hFit u' hu' y hy z' hz').1)
  have hTu : ContinuousOn (fun xy : ℝ×ℝ => gradeWeight p R xy.2 • Fz xy.1 xy.2 (1/2)) (unit×ˢ unit) :=
    ((hW.comp continuous_snd).continuousOn).smul
      (hFz.comp (by fun_prop : ContinuousOn (fun xy : ℝ×ℝ => (xy.1,xy.2,(1/2:ℝ))) (unit×ˢ unit))
        (fun xy hxy => ⟨hxy.1,hxy.2,hhalf⟩))
  have hQTu : Continuous (fun xy : ℝ×ℝ => gradeWeight p R xy.2 • QcubeZ p F xy.1 xy.2 (1/2)) :=
    (hW.comp continuous_snd).smul ((QcubeZ_cont p F).comp
      (by fun_prop : Continuous (fun xy : ℝ×ℝ => (xy.1,xy.2,(1/2:ℝ)))))
  have hDu :
      ‖P.du-Q.du‖≤L*D := by
    apply interval_gap h₀ hu (by positivity)
      (parametric_integral_square (F:=fun x y=>gradeWeight p R y • QcubeZ p F x y (1/2)) hQTu.continuousOn)
      (parametric_integral_square (F:=fun x y=>gradeWeight p R y • Fz x y (1/2)) hTu)
    intro x hx
    apply weighted_gap h₀ h₁ hD hL
      (((QcubeZ_cont p F).comp (by fun_prop : Continuous (fun y : ℝ => (x,y,(1/2:ℝ))))).continuousOn)
      (hFz.comp (by fun_prop : ContinuousOn (fun y : ℝ => (x,y,(1/2:ℝ))) unit)
        (fun y hy => ⟨hx,hy,hhalf⟩)) hW hWb
    exact fun y hy => (hFit x hx y hy (1/2) hhalf).2
  have hGu (v' : ℝ) (hv' : v'∈unit) :
      ‖(∫ x in (0:ℝ)..u, Qcube p F x v' (1/2))-(∫ x in (0:ℝ)..u, F x v' (1/2))‖≤D :=
    interval_gap h₀ hu hD
      (((Qcube_cont p F).comp (by fun_prop : Continuous (fun x : ℝ => (x,v',(1/2:ℝ))))).continuousOn)
      (hU v' (1/2) hv' hhalf) (fun x hx => (hFit x hx v' hv' (1/2) hhalf).1)
  have hZu (z' : ℝ) (hz' : z'∈unit) :
      ‖(∫ x in (0:ℝ)..z', Qcube p F u 0 x)-(∫ x in (0:ℝ)..z', F u 0 x)‖≤D :=
    interval_gap h₀ hz' hD
      (((Qcube_cont p F).comp (by fun_prop : Continuous (fun x : ℝ => (u,(0:ℝ),x)))).continuousOn)
      (hZ u 0 hu h₀) (fun x hx => (hFit u hu 0 h₀ x hx).1)
  refine ⟨hPrim 0 1 (1/2) h₀ h₁ hhalf,hPrim u 1 (1/2) hu h₁ hhalf,hPrim u v z hu hv hz,hDu,?_ ,?_⟩
  · dsimp only [P,Q,primitives]
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (hGu 0 h₀) (hGu 1 h₁)).trans_eq (by ring))
  · dsimp only [P,Q,primitives]
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (hZu z hz) (hZu (1/2) hhalf)).trans_eq (by ring))

set_option maxHeartbeats 850000 in
/-- Pure L-th derivative bounds for the actual Banach-valued force
cube suffice for all six ε₀²¹ primitive budgets passed to the actual
affine table. The only geometric input here is the source grade bound. -/
theorem scheduled_primitive_gaps {A K s C d : ℕ} {B R : ℝ}
    (hk : 84≤K) (hK : K=2^s) (hKA : A^2≤K) (hA : 1+2*(3+3*C+23)≤A)
    (hd : (d:ℝ)≤W K) (hB : 0≤B)
    (hB' : B≤√(d:ℝ)*(bits A K s:ℝ)^(C*bits A K s))
    (hα : (2^(s*A):ℕ)*alpha (s*A) R≤bits A K s)
    (F Fz : ℝ→ℝ→ℝ→V)
    (hF : ContinuousOn (fun z : ℝ×ℝ×ℝ => F z.1 z.2.1 z.2.2) (unit×ˢ unit×ˢ unit))
    (hFz : ContinuousOn (fun z : ℝ×ℝ×ℝ => Fz z.1 z.2.1 z.2.2) (unit×ˢ unit×ˢ unit))
    (certU : ∀ v∈unit, ∀ z∈unit, SliceCertificate (bits A K s-4) (fun x => F x v z) B)
    (certV : ∀ u∈unit, ∀ z∈unit, SliceCertificate (bits A K s-4) (fun y => F u y z) B)
    (certZ : ∀ u∈unit, ∀ v∈unit, SliceCertificate (bits A K s-4) (fun t => F u v t) B)
    (hDeriv : ∀ u (hu : u∈unit) v (hv : v∈unit) z, z∈unit →
      (certZ u hu v hv).profiles 1 z=Fz u v z)
    {u v z : ℝ} (hu : u∈unit) (hv : v∈unit) (hz : z∈unit) :
    let P := primitives (s*A) R (Qcube (s*A) F) (QcubeZ (s*A) F) u v z
    let Q := primitives (s*A) R F Fz u v z
    let D := ε₀ A K^21
    ‖P.d₀-Q.d₀‖≤D ∧ ‖P.d₁-Q.d₁‖≤D ∧ ‖P.dv-Q.dv‖≤D ∧
    ‖P.du-Q.du‖≤D ∧ ‖P.gd-Q.gd‖≤D ∧ ‖P.zv-Q.zv‖≤D := by
  intro P Q D
  let e := ε₀ A K
  obtain ⟨he,he4⟩ := precision_positive_small (by omega) hK (show 1≤A by omega)
  have he1 : e≤1 := by linarith only [he4]
  have hL1 : (bits A K s:ℝ)≤e⁻¹ := by
    dsimp only [e]
    rw [ε₀_dyadic (by omega : 16≤K) hK,inv_inv]
    exact_mod_cast (show bits A K s < 2^bits A K s from Nat.lt_two_pow_self).le
  have h2 : (2:ℝ)≤e⁻¹ :=
    (show (2:ℝ)≤(1/4:ℝ)⁻¹ by norm_num).trans (inv_anti₀ he he4)
  have hLoss {x : ℝ} (hx : x≤e⁻¹) : x*e^23≤D := by
    change _≤e^21
    calc
      _ ≤ e⁻¹*e^23 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = e^22 := by rw [show (23:ℕ)=1+22 by decide,pow_add,pow_one,← mul_assoc,inv_mul_cancel₀ he.ne',one_mul]
      _ ≤ _ := pow_le_pow_of_le_one he.le he1 (by decide)
  have hFit (x : ℝ) (hx : x∈unit) (y : ℝ) (hy : y∈unit) (t : ℝ) (ht : t∈unit) :
      ‖Qcube (s*A) F x y t-F x y t‖≤e^23 ∧
        ‖QcubeZ (s*A) F x y t-Fz x y t‖≤e^23 := by
    have hE := scheduled_interpolation hk hK hKA hA hd hB hB' F certU certV certZ hx hy ht
    have hEq : (2:ℕ)^(s*A)=M₀ A K := (M₀_dyadic hK).symm
    simpa only [hDeriv x hx y hy t ht, Qcube,QcubeZ,hEq,norm_sub_rev] using hE
  have hα' : ((2^(s*A):ℕ):ℝ)*alpha (s*A) R≤(bits A K s:ℝ) := by exact hα
  obtain ⟨h0,h1,hv',hu',hg,hz'⟩ := primitive_gaps (s*A) R (bits A K s) (e^23)
    F Fz hF hFz hα' (by positivity) (by positivity) hFit hu hv hz
  exact ⟨h0.trans (hLoss hL1),h1.trans (hLoss hL1),hv'.trans (hLoss hL1),
    hu'.trans (hLoss hL1),hg.trans (hLoss h2),hz'.trans (hLoss h2)⟩

end
end ColdStartV13.FreshPrimitiveFit

#print axioms ColdStartV13.FreshPrimitiveFit.primitive_gaps
#print axioms ColdStartV13.FreshPrimitiveFit.scheduled_primitive_gaps
