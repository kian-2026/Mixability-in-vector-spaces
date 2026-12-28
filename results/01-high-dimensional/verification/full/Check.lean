import AllDimensions
import AmbientBalanced
import Anchor
import AnchorTail
import AnchorTailPrice
import AnchorTailRepeat
import AssembleRows
import Assembly
import Asymptotic
import Attain
import AttainCost
import BMBox
import BMLimit
import BMRank
import BMSplit
import Base
import BatchMove
import Bisection
import Bodies
import Boundary
import CGDepth
import CandidateLaw
import CapInput
import Cheeger
import CheegerGap
import CommonSpace
import CompactApprox
import CompactMix
import Complete
import CompletedRows
import CrossMoves
import CrossView
import Cut
import CutGeneral
import CutLift
import Cylinder
import DensityContrast
import DensityEnergy
import DensityLaw
import DensityPath
import DensityTransport
import Depth
import DepthReal
import EquationEleven
import Estimates
import ExactRepair
import Explicit
import ExplicitFinal
import External
import FinishRow
import FinishTranscript
import FirstTilt
import ForecastLaw
import GSAssembly
import GSAtoms
import GSBlend
import GSCost
import GSFields
import GSRows
import GSVector
import GapExplicit
import GaugeLaw
import GaussAction
import GaussClock
import GaussDiff
import GaussianPair
import Geometry
import HalfVolume
import Halfspace
import HighVerified
import History
import Index
import InitialCharge
import InitialGroup
import InitialSlots
import InitialTilt
import InitialView
import Interior
import Iteration
import KLSBridge
import KLSDefinitions
import KLSDensity
import Kantorovich
import KantorovichCompact
import KantorovichFinite
import KantorovichInterface
import KantorovichLimit
import KantorovichTests
import Last
import LeafProduct
import LemmaFive
import LemmaSix
import LevelKernel
import LogVolume
import LowEndpoints
import MainAsymptotic
import MedianMAD
import MedianMoment
import MedianRatio
import MergeStep
import Minimize
import Mixability
import Moments
import NumericalRepair
import OffDiagonal
import PairMoments
import Partition
import Partners
import Poincare
import PointMoments
import Port435
import PositiveRows
import PositiveShift
import PotentialApprox
import PotentialAtom
import PotentialCut
import PotentialJoin
import PotentialStatic
import PredictiveRows
import PrefixRow
import PrescribedLaw
import Price
import PriceBudget
import PriceClasses
import PriceConsequences
import PriceDual
import PriceEndpoint
import PriceExponential
import PriceKernels
import PriceMeasure
import PriceNormalize
import PriceRows
import PriceSeparation
import PriceSlots
import PriceTilt
import PriceWitness
import Probability
import ProjectionBound
import Radial
import RadiusLaplace
import RadiusStep
import Rates
import RecoverContrast
import Repair
import RepeatedCut
import RepeatedPartner
import Reservations
import Restoration
import Restriction
import RiskJensen
import RowEstimates
import RowGlue
import RowInputs
import RowProduct
import RowSpeed
import RowSuffix
import RowTranscript
import RowTransport
import Rows
import RunRoute
import Schedule
import ScheduleData
import ScheduleGaussian
import ScheduleKernel
import ScheduleRecord
import ScheduleRows
import Shift
import ShiftLaw
import ShiftScores
import ShiftedMAD
import Simplex
import SimplexBasis
import SimplexCyclic
import SimplexFull
import SimplexTilt
import SlotOrder
import SpeedWitness
import Stein
import SteinAction
import SteinDual
import SteinFlow
import SteinKernel
import SteinLimit
import SteinLimitDefs
import SteinLinear
import SteinMatch
import SteinMoments
import SteinProduct
import SteinRotation
import SteinSwap
import SteinTrace
import SteinVolume
import SteinWeakField
import SteinWeakIdentity
import SteinWeakMatrix
import SteinWeakPositive
import SteinWeights
import StepCorrection
import StepRealize
import StrongStein
import Survival
import TerminalStep
import TheoremOne
import TheoremTwo
import Threshold14000
import Threshold9000
import Ticket
import TiltDefs
import TiltSelect
import Tower
import TransportPair
import TreeView
import UniformMove
import UniformVolume
import Untilted
import VerifiedKLS14
import VerifiedKLS25
import VolumeRows
import WangHigh
import WhiteBall
import WhiteMAD
import WhiteVolume
import WhitenedRays

#check ConvexMix.Body.theorem1_verified
#print axioms ConvexMix.Body.theorem1_verified
#check ConvexMix.Body.theorem1_sharp_verified
#print axioms ConvexMix.Body.theorem1_sharp_verified
#check ConvexMix.Body.wang_high_dimensional
#print axioms ConvexMix.Body.wang_high_dimensional
#check ConvexMix.Body.lemmaA_verified
#print axioms ConvexMix.Body.lemmaA_verified
#check ConvexMix.Body.corollary1_verified
#print axioms ConvexMix.Body.corollary1_verified
#check ConvexMix.Body.theorem2_9000
#print axioms ConvexMix.Body.theorem2_9000
#check ConvexMix.Body.theorem2_14000
#print axioms ConvexMix.Body.theorem2_14000
#check ConvexMix.boundary_verified
#print axioms ConvexMix.boundary_verified
#check ConvexMix.gaussian_estimate
#print axioms ConvexMix.gaussian_estimate
#check KLS.klsConjecture
#print axioms KLS.klsConjecture
#check ConvexMix.Body.lemma1_interior
#print axioms ConvexMix.Body.lemma1_interior
#check ConvexMix.Body.lemma1_dominated
#print axioms ConvexMix.Body.lemma1_dominated
#check ConvexMix.Body.reflectedReal_interior
#print axioms ConvexMix.Body.reflectedReal_interior
#check ConvexMix.Body.reflected_small_depth
#print axioms ConvexMix.Body.reflected_small_depth
#check ConvexMix.Body.depth_unconditional_real
#print axioms ConvexMix.Body.depth_unconditional_real
#check ConvexMix.Body.depth_real_sup
#print axioms ConvexMix.Body.depth_real_sup
#check ConvexMix.Body.whiteGap_iff_optimal_le
#print axioms ConvexMix.Body.whiteGap_iff_optimal_le
#check ConvexMix.Body.projection_fourth_le_nine
#print axioms ConvexMix.Body.projection_fourth_le_nine
#check ConvexMix.Body.median_score
#print axioms ConvexMix.Body.median_score
#check ConvexMix.Body.truncated_score
#print axioms ConvexMix.Body.truncated_score
#check ConvexMix.DensityPath.density_coupling
#print axioms ConvexMix.DensityPath.density_coupling
#check ConvexMix.Body.depth_euclidean_min
#print axioms ConvexMix.Body.depth_euclidean_min
#check ConvexMix.Body.depth_continuous
#print axioms ConvexMix.Body.depth_continuous
#check ConvexMix.Body.depth_quasiconcave
#print axioms ConvexMix.Body.depth_quasiconcave
#check ConvexMix.Body.depth_pos_iff_interior
#print axioms ConvexMix.Body.depth_pos_iff_interior
#check ConvexMix.Body.score_shift
#print axioms ConvexMix.Body.score_shift
#check ConvexMix.Body.lemma5_gaussian
#print axioms ConvexMix.Body.lemma5_gaussian
#check ConvexMix.Body.lemma5_rows
#print axioms ConvexMix.Body.lemma5_rows
#check ConvexMix.Body.lemma6_shift
#print axioms ConvexMix.Body.lemma6_shift
#check ConvexMix.DensityPath.price_coupling
#print axioms ConvexMix.DensityPath.price_coupling
#check ConvexMix.DensityPath.lemma6_cost
#print axioms ConvexMix.DensityPath.lemma6_cost
#check ConvexMix.DensityPath.recover_contrast
#print axioms ConvexMix.DensityPath.recover_contrast
#check ConvexMix.Stein.sharp_sum
#print axioms ConvexMix.Stein.sharp_sum
#check ConvexMix.Stein.sum_speed
#print axioms ConvexMix.Stein.sum_speed
#check ConvexMix.Stein.speed_transport59
#print axioms ConvexMix.Stein.speed_transport59
#check ConvexMix.SteinMoments.matrix_bounds
#print axioms ConvexMix.SteinMoments.matrix_bounds
#check ConvexMix.Body.four_rows
#print axioms ConvexMix.Body.four_rows
#check ConvexMix.Body.untilted_rows
#print axioms ConvexMix.Body.untilted_rows
#check ConvexMix.Body.four_rows_transport
#print axioms ConvexMix.Body.four_rows_transport
#check ConvexMix.Body.untilted_rows_transport
#print axioms ConvexMix.Body.untilted_rows_transport
#check ConvexMix.Body.build_completed
#print axioms ConvexMix.Body.build_completed
#check ConvexMix.Body.explicit9000
#print axioms ConvexMix.Body.explicit9000
#check ConvexMix.Body.explicit14000
#print axioms ConvexMix.Body.explicit14000
#check ConvexMix.Body.explicit9000_sharp
#print axioms ConvexMix.Body.explicit9000_sharp
#check ConvexMix.Body.explicit14000_sharp
#print axioms ConvexMix.Body.explicit14000_sharp
#check ConvexMix.Body.wang9000
#print axioms ConvexMix.Body.wang9000
#check ConvexMix.Body.wang14000
#print axioms ConvexMix.Body.wang14000
#check ConvexMix.Body.transport9000
#print axioms ConvexMix.Body.transport9000
#check ConvexMix.Body.transport14000
#print axioms ConvexMix.Body.transport14000
#check ConvexMix.Body.wang_iff_balanced
#print axioms ConvexMix.Body.wang_iff_balanced
#check ConvexMix.SteinInput.iff_positive_trace
#print axioms ConvexMix.SteinInput.iff_positive_trace
#check ConvexMix.strong_stein
#print axioms ConvexMix.strong_stein
#check ConvexMix.Stein.transport_limit
#print axioms ConvexMix.Stein.transport_limit
#check ConvexMix.SteinLimit.row_transport
#print axioms ConvexMix.SteinLimit.row_transport
#check ConvexMix.Schedule.Seed.simultaneous
#print axioms ConvexMix.Schedule.Seed.simultaneous
#check ConvexMix.Schedule.Step.correction
#print axioms ConvexMix.Schedule.Step.correction
#check ConvexMix.Schedule.Route.run
#print axioms ConvexMix.Schedule.Route.run
#check ConvexMix.Body.volume_transport
#print axioms ConvexMix.Body.volume_transport
#check ConvexMix.Body.volume_transports
#print axioms ConvexMix.Body.volume_transports
#check ConvexMix.Body.lemma5_volume
#print axioms ConvexMix.Body.lemma5_volume
#check ConvexMix.Body.lemma5_pair
#print axioms ConvexMix.Body.lemma5_pair
#check ConvexMix.Body.lemma5_volume_positive
#print axioms ConvexMix.Body.lemma5_volume_positive
#check ConvexMix.Body.lemma5_pair_positive
#print axioms ConvexMix.Body.lemma5_pair_positive
#check ConvexMix.Body.proposition2
#print axioms ConvexMix.Body.proposition2
#check ConvexMix.Body.proposition2_partners
#print axioms ConvexMix.Body.proposition2_partners
#check ConvexMix.Body.lemma7_gap
#print axioms ConvexMix.Body.lemma7_gap
#check ConvexMix.Body.sharp9000_gap
#print axioms ConvexMix.Body.sharp9000_gap
#check ConvexMix.Body.sharp14000_gap
#print axioms ConvexMix.Body.sharp14000_gap
#check ConvexMix.Body.stein_limit
#print axioms ConvexMix.Body.stein_limit
#check ConvexMix.Body.lemma4_repair
#print axioms ConvexMix.Body.lemma4_repair
#check ConvexMix.Body.lemma3_shift
#print axioms ConvexMix.Body.lemma3_shift
#check ConvexMix.Body.theorem1_ambient
#print axioms ConvexMix.Body.theorem1_ambient
#check ConvexMix.Body.prescribed_on_body
#print axioms ConvexMix.Body.prescribed_on_body
#check ConvexMix.Body.cylinderLaw_uniform
#print axioms ConvexMix.Body.cylinderLaw_uniform
#check ConvexMix.Body.project_count_band
#print axioms ConvexMix.Body.project_count_band
#check ConvexMix.Body.wang_critical_iff
#print axioms ConvexMix.Body.wang_critical_iff
#check ConvexMix.Body.critical_one
#print axioms ConvexMix.Body.critical_one
#check ConvexMix.Body.theorem1_projection_verified
#print axioms ConvexMix.Body.theorem1_projection_verified
#check ConvexMix.Body.threshold_bounds_verified
#print axioms ConvexMix.Body.threshold_bounds_verified
#check ConvexMix.Body.threshold_isLeast_verified
#print axioms ConvexMix.Body.threshold_isLeast_verified
#check ConvexMix.Body.finite_endpoint_reduction_verified
#print axioms ConvexMix.Body.finite_endpoint_reduction_verified
#check ConvexMix.Body.simplex_uniform_cyclic
#print axioms ConvexMix.Body.simplex_uniform_cyclic
#check ConvexMix.Body.simplex_cyclic_mix
#print axioms ConvexMix.Body.simplex_cyclic_mix
#check ConvexMix.Body.simplex_minimum
#print axioms ConvexMix.Body.simplex_minimum
#check ConvexMix.Body.simplex_center_forced
#print axioms ConvexMix.Body.simplex_center_forced
#check ConvexMix.Body.simplex_tilt_obstruction
#print axioms ConvexMix.Body.simplex_tilt_obstruction
#check ConvexMix.Body.SimplexFrame.tilted_mean
#print axioms ConvexMix.Body.SimplexFrame.tilted_mean
#check ConvexMix.strong_stein_positive
#print axioms ConvexMix.strong_stein_positive
#check ConvexMix.positive_stein_approx
#print axioms ConvexMix.positive_stein_approx
#check ConvexMix.Body.positive_stein
#print axioms ConvexMix.Body.positive_stein
#check ConvexMix.Body.stein_input
#print axioms ConvexMix.Body.stein_input
#check ConvexMix.DensityPath.lemma6_cost_positive
#print axioms ConvexMix.DensityPath.lemma6_cost_positive
#check ConvexMix.Body.lemma6_shift_positive
#print axioms ConvexMix.Body.lemma6_shift_positive
#check ConvexMix.Schedule.Ticket.conditional
#print axioms ConvexMix.Schedule.Ticket.conditional
#check ConvexMix.Schedule.Ticket.increment
#print axioms ConvexMix.Schedule.Ticket.increment
#check ConvexMix.Body.proposition2_tilted_rows
#print axioms ConvexMix.Body.proposition2_tilted_rows
#check ConvexMix.Body.proposition2_untilted_rows
#print axioms ConvexMix.Body.proposition2_untilted_rows
#check ConvexMix.Price.norming_function
#print axioms ConvexMix.Price.norming_function
#check ConvexMix.Price.norming_sign
#print axioms ConvexMix.Price.norming_sign
#check ConvexMix.Body.tilted_price_exact
#print axioms ConvexMix.Body.tilted_price_exact
#check ConvexMix.Body.balanced_iff_continuous
#print axioms ConvexMix.Body.balanced_iff_continuous
#check ConvexMix.Body.balanced_iff_no_separator
#print axioms ConvexMix.Body.balanced_iff_no_separator
#check ConvexMix.Body.balanced_iff_feasible
#print axioms ConvexMix.Body.balanced_iff_feasible
#check ConvexMix.Body.corollary1_strict
#print axioms ConvexMix.Body.corollary1_strict
#check ConvexMix.Body.volume_constant_optimal
#print axioms ConvexMix.Body.volume_constant_optimal
#check ConvexMix.Body.corollary1_L1
#print axioms ConvexMix.Body.corollary1_L1
#check ConvexMix.Price.Feasible.congr_ae
#print axioms ConvexMix.Price.Feasible.congr_ae
#check ConvexMix.Price.distance_congr_ae
#print axioms ConvexMix.Price.distance_congr_ae
#check ConvexMix.Body.aggregate_jensen
#print axioms ConvexMix.Body.aggregate_jensen
#check ConvexMix.Body.aggregate_strict_iff
#print axioms ConvexMix.Body.aggregate_strict_iff
#check ConvexMix.Body.aggregate_quadratic_iff
#print axioms ConvexMix.Body.aggregate_quadratic_iff
#check ConvexMix.Body.aggregate_all_iff
#print axioms ConvexMix.Body.aggregate_all_iff
#check ConvexMix.Body.equation_eleven
#print axioms ConvexMix.Body.equation_eleven
#check ConvexMix.Body.numerical_partners
#print axioms ConvexMix.Body.numerical_partners
#check ConvexMix.Body.numerical_repair
#print axioms ConvexMix.Body.numerical_repair
#check ConvexMix.Body.theorem2_14000_verified
#print axioms ConvexMix.Body.theorem2_14000_verified
#check ConvexMix.Body.theorem2_sharp14000
#print axioms ConvexMix.Body.theorem2_sharp14000
#check ConvexMix.Body.wang14000_verified
#print axioms ConvexMix.Body.wang14000_verified
#check ConvexMix.Body.realization14000
#print axioms ConvexMix.Body.realization14000
#check ConvexMix.Body.lemma7_14000
#print axioms ConvexMix.Body.lemma7_14000
#check ConvexMix.Body.proposition2_14000
#print axioms ConvexMix.Body.proposition2_14000
#check ConvexMix.Body.partners14000
#print axioms ConvexMix.Body.partners14000
#check ConvexMix.Body.threshold14000
#print axioms ConvexMix.Body.threshold14000
#check ConvexMix.Body.allDimensions14000
#print axioms ConvexMix.Body.allDimensions14000
#check ConvexMix.Body.finiteReduction14000
#print axioms ConvexMix.Body.finiteReduction14000
#check ConvexMix.Body.poincare25_variance
#print axioms ConvexMix.Body.poincare25_variance
#check ConvexMix.Body.tilted14000
#print axioms ConvexMix.Body.tilted14000
#check ConvexMix.Body.untilted14000
#print axioms ConvexMix.Body.untilted14000
#check ConvexMix.Body.partners_law14000
#print axioms ConvexMix.Body.partners_law14000
#check ConvexMix.Body.verified_gap25
#print axioms ConvexMix.Body.verified_gap25
#check ConvexMix.Body.verified_volumeGap25
#print axioms ConvexMix.Body.verified_volumeGap25
#check KLS149963.universalPoincareUpper_lt_fifteen
#print axioms KLS149963.universalPoincareUpper_lt_fifteen
#check ConvexMix.Body.theorem2_9000_verified
#print axioms ConvexMix.Body.theorem2_9000_verified
#check ConvexMix.Body.theorem2_sharp9000
#print axioms ConvexMix.Body.theorem2_sharp9000
#check ConvexMix.Body.wang9000_verified
#print axioms ConvexMix.Body.wang9000_verified
#check ConvexMix.Body.realization9000
#print axioms ConvexMix.Body.realization9000
#check ConvexMix.Body.lemma7_9000
#print axioms ConvexMix.Body.lemma7_9000
#check ConvexMix.Body.proposition2_9000
#print axioms ConvexMix.Body.proposition2_9000
#check ConvexMix.Body.partners9000
#print axioms ConvexMix.Body.partners9000
#check ConvexMix.Body.threshold9000
#print axioms ConvexMix.Body.threshold9000
#check ConvexMix.Body.allDimensions9000
#print axioms ConvexMix.Body.allDimensions9000
#check ConvexMix.Body.finiteReduction9000
#print axioms ConvexMix.Body.finiteReduction9000
#check ConvexMix.Body.poincare14_variance
#print axioms ConvexMix.Body.poincare14_variance
#check ConvexMix.Body.tilted9000
#print axioms ConvexMix.Body.tilted9000
#check ConvexMix.Body.untilted9000
#print axioms ConvexMix.Body.untilted9000
#check ConvexMix.Body.partners_law9000
#print axioms ConvexMix.Body.partners_law9000
#check ConvexMix.Body.verified_gap14
#print axioms ConvexMix.Body.verified_gap14
#check ConvexMix.Body.verified_volumeGap14
#print axioms ConvexMix.Body.verified_volumeGap14
#check KLSConstantImprovement.OriginalQuartic13999Endpoint.universal_poincare_lt_fourteen
#print axioms KLSConstantImprovement.OriginalQuartic13999Endpoint.universal_poincare_lt_fourteen
#check ConvexMix.Body.theorem2_verified
#print axioms ConvexMix.Body.theorem2_verified
#check ConvexMix.Body.sharp_threshold_verified
#print axioms ConvexMix.Body.sharp_threshold_verified
#check ConvexMix.Body.explicit_threshold_bounds
#print axioms ConvexMix.Body.explicit_threshold_bounds
#check ConvexMix.Body.universal_count_iff
#print axioms ConvexMix.Body.universal_count_iff
#check ConvexMix.Body.counterexample_range
#print axioms ConvexMix.Body.counterexample_range
#check ConvexMix.Body.replacement9000
#print axioms ConvexMix.Body.replacement9000
