module

public import Parisi.Brascamp.Assembly.Energy
public import Parisi.Brascamp.Assembly.Transport
public import Parisi.Brascamp.Assembly.Moments
public import Parisi.Brascamp.Assembly.Approximation
public import Parisi.Brascamp.Assembly.Limit
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem brascamp_of_bounds (hs : blSmoothStatement) (hl : blLipschitzStatement) :
    BrascampStatement := by
  intro I _ _ P c hc hP
  exact ⟨hs I P c hc hP, hl I P c hc hP⟩

theorem brascampPackage_of_leaves
    (coord : blCoordStatement) (second : blSecondStatement)
    (form : blFormStatement) (positive : blPositiveStatement)
    (inv : blInverseStatement) (cont : blContinuousStatement)
    (normalize : blNormalizeStatement) (reindex : blReindexStatement)
    (kls : blKLSStatement) (integrate : blIntegralStatement)
    (tangent : blTangentStatement) (linear : blLinearStatement)
    (gaussian : blGaussianStatement) (weight : blWeightStatement)
    (metric : blMetricStatement) (growth : blGrowthStatement)
    (mollSmooth : blMollifySmoothStatement) (mollLip : blMollifyLipStatement)
    (mollError : blMollifyErrorStatement) (direction : blDirectionStatement)
    (dual : blDualStatement) (average : blAverageStatement)
    (limit : blVarianceLimitStatement) : BrascampPackageStatement := by
  intro _
  have hpt := blPointwise_of_coordinates coord second form positive inv cont
  have hd := blDensity_of_normalize_reindex normalize reindex
  have hs := blSmooth_of_density_pointwise_kls hd hpt integrate kls
  have hq := blQuadratic_of_tangent_linear tangent linear
  have hm := blMoment_of_quadratic_gaussian hq gaussian weight
  have hc := blLipContinuous_of_metric metric
  have hi := blLipSquare_of_moment_growth hm hc growth
  have ha := blApprox_of_mollification metric hc mollSmooth mollLip mollError
  have hg := blGradient_of_direction_dual metric direction dual
  have hsl := blSmoothLip_of_gradient hs hi hg average
  exact brascamp_of_bounds hs (blLipschitz_of_approx_limit hc hi hsl ha limit)

end Parisi
