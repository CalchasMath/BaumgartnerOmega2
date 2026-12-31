import Baumgartner

open BAOmega2

-- Least strict bounds for countable sets
#print axioms Bounds.initialCountable
#print axioms Bounds.boundedBy
#print axioms Bounds.few_bounds

-- Thinning and the chain condition
#print axioms noInfiniteRun
#print axioms HeightData.reset
#print axioms HeightData.stabilize

-- Reading names and assembling isomorphisms
#print axioms DenseOrder.card

-- The Boolean algebra and the internal sentence
#print axioms Internal.sentence
#print axioms Internal.collapse
#print axioms Internal.Gap.next
#print axioms Internal.extract
#print axioms Internal.ReadsBits.before
#print axioms Internal.ReadsBits.full
#print axioms Internal.Match.iso
#print axioms Internal.Solves.transitive_model

-- Small forcing over an inaccessible height
#print axioms Internal.height_of_small

-- Agreement with the real-line formulation on the two-element algebra
#print axioms Calibration.calibration
#print axioms Calibration.omegaTwo

-- Thinning and bounded predictions
#print axioms Agreement.OnInitial.small
#print axioms Agreement.avoid_of_columns
#print axioms Diagonal.Records.prevent
#print axioms Diagonal.localize
#print axioms Diagonal.diagonalizes
#print axioms Diagonal.closed
#print axioms Diagonal.chain
#print axioms Diagonal.reduction

-- The matching sentence inside a model of ZFC
#print axioms Internal.nm_sentence
#print axioms Internal.inj_graph
#print axioms Internal.count_exception
#print axioms Internal.nm_at
#print axioms Internal.nm_model
#print axioms Diagonal.size

-- Restriction and preservation
#print axioms Diagonal.Series.restrict_prior
#print axioms Diagonal.Series.linked_iff
#print axioms Diagonal.Series.splice
#print axioms Preservation.Relative.preserves

-- A single move and countable limits below the master
#print axioms Preservation.Local.small
#print axioms Lift.hit_antichain
#print axioms Lift.strong_reduction
#print axioms Lift.sharp_all
#print axioms Lift.answer_below
#print axioms Lift.answers
#print axioms Lift.Answer.change
#print axioms Lift.Change.agree
#print axioms Lift.Change.inside
#print axioms Lift.Frame.finish
#print axioms Lift.Descending.bound
#print axioms Lift.Limit.interior
#print axioms Lift.Limit.tracks
#print axioms Lift.Limit.shows
#print axioms Lift.Change.later_mark

-- Comparison heights and bounded answers
#print axioms Ranks.Rule.prior_name
#print axioms Ranks.book
#print axioms Ranks.Book.stock_small
#print axioms Ranks.Book.combine_mem
#print axioms Ranks.Growth.many
#print axioms Ranks.Book.rule_local
#print axioms Ranks.Book.height_spec
#print axioms Ranks.Book.ClosedAt.earlier
#print axioms Ranks.Book.ClosedAt.answer

-- Comparison by induction on the length of the prefix
#print axioms Compare.Plan.Focus.same
#print axioms Compare.Plan.Focus.choose
#print axioms Compare.Plan.Act.bounded
#print axioms Compare.Plan.advance
#print axioms Compare.sequence
#print axioms Compare.Plan.limit_bounded
#print axioms Compare.Plan.Run.union
#print axioms Compare.Plan.compares
#print axioms Compare.Plan.compare

-- From the preparatory order to a model of the matching inequality
#print axioms Compare.imposed
#print axioms Compare.Plan.prepare
#print axioms Compare.Plan.contact
#print axioms Compare.test_of_reflects
#print axioms Compare.Preparation.tests
#print axioms Compare.Preparation.preserves

-- Coordinate orders, canonical limits and lifts
#print axioms Network.Force.put_law
#print axioms Network.Force.limit_le
#print axioms Network.Force.le_limit
#print axioms Network.Force.limit_tail
#print axioms Network.Force.limit_cut
#print axioms Network.Encoding.prefix_image
#print axioms Network.Encoding.copy
#print axioms Network.Encoding.continuous

-- The top row and its two chain conditions
#print axioms Row.Joins.uniform
#print axioms Row.Reading.Mix.under
#print axioms Row.Reading.projection
#print axioms Row.Reading.pure_bound
#print axioms Row.Reading.preserves
#print axioms Network.delta
#print axioms Network.Levels.pair
#print axioms Row.Reading.chain
#print axioms Row.Reading.properties

-- The concrete top row, growth, and the conditional model
#print axioms Prepare.address
#print axioms Prepare.codes
#print axioms Prepare.Codes.evaluates
#print axioms Prepare.Codes.Evaluates.many
#print axioms Prepare.Codes.Evaluates.growth

-- The explicit master and comparison
#print axioms MasterRow.Lists.build
#print axioms MasterRow.Lists.Builds.same
#print axioms MasterRow.check_at
#print axioms MasterRow.master

-- Order comparison on the copy and the concrete support system
#print axioms Reflect.Frame.on_iff
#print axioms Reflect.Frame.same
#print axioms Reflect.Frame.order
#print axioms Reflect.Frame.place
#print axioms Ground.Key.wf
#print axioms Ground.shape
#print axioms Ground.layout
#print axioms Ground.levels
#print axioms Ground.collapse

-- Universal local rules and the size of the order
#print axioms Ground.tables
#print axioms Ground.realizes
#print axioms Ground.collapses
#print axioms Ground.columns
#print axioms Ground.words
#print axioms Ground.codes

-- The preparation from one normal fine measure
#print axioms Echo.Strip.cuts
#print axioms Echo.Strip.few
#print axioms Echo.Strip.write
#print axioms Echo.Strip.labels
#print axioms Echo.Strip.agrees
#print axioms Measured.fixed_set
#print axioms Measured.Scheme.normal
#print axioms Measured.Scheme.constant
#print axioms Measured.Scheme.represented
#print axioms Measured.Scheme.complete
#print axioms Measured.Scheme.copy
#print axioms Measured.high
#print axioms Measured.scheme
#print axioms matching_model_of_measure
#print axioms matching_model_of_supercompact

-- Forcing without a model height
#print axioms Measured.force_of_measure
#print axioms Measured.Matching.model
#print axioms matching_forcing_of_supercompact

-- Free choices over the matching forcing
#print axioms Over.global
#print axioms Over.lists
#print axioms Over.ranking
#print axioms Over.coding
#print axioms Sparsify.one
#print axioms Sparsify.rows
#print axioms Sparsify.few_here
#print axioms Sparsify.collisions
#print axioms Sparsify.grid
#print axioms Sparsify.select
#print axioms FreeName.last
#print axioms FreeName.choose

-- Amalgamation above the matching forcing
#print axioms Relative.Base.CC.overlap
#print axioms Relative.Base.CC.trim
#print axioms Relative.pools
#print axioms Relative.Prediction.choose
#print axioms Relative.Prediction.noRigid
#print axioms Relative.Prediction.vary
#print axioms Relative.Prediction.realize
#print axioms Relative.Prediction.align
#print axioms Relative.Prediction.compare
#print axioms Relative.Round.amalgamate
#print axioms Relative.Round.prepare
#print axioms Relative.Round.extend

-- One order over the matching preparation
#print axioms Relative.antichain
#print axioms Relative.Base.Big.root
#print axioms Relative.Base.CC.preserves
#print axioms Combined.Cond.lift
#print axioms Combined.Cond.splice
#print axioms Combined.at_limit
#print axioms Combined.chain
#print axioms Combined.action_works
#print axioms Combined.matched
#print axioms Combined.coded
#print axioms Combined.build

-- A schedule chosen by forcing
#print axioms Schedule.Product.localize
#print axioms Schedule.Product.preserves
#print axioms Schedule.Product.avoids
#print axioms Schedule.Product.prepare
#print axioms Schedule.Outer.width
#print axioms Schedule.family_code
#print axioms Schedule.early_family
#print axioms Schedule.fresh
#print axioms Schedule.ask_on
#print axioms Schedule.schedule
#print axioms Schedule.respond
#print axioms Schedule.isomorphisms
#print axioms Schedule.solve
#print axioms CanForce.realizes
#print axioms RealizesBA.model
#print axioms realizes_of_measure
#print axioms realizes_of_supercompact
#print axioms ba_below
#print axioms ChangeUniverse.transport
#print axioms ba_of_measure
#print axioms ba_of_supercompact

-- Additional checks
#print axioms Combined.Read.local_code
#print axioms Agreement.Avoids

-- Arbitrary real endpoints
#print axioms AmbientDense.order
#print axioms DenseOrder.spread
#print axioms DenseOrder.copy
#print axioms intervalBA_iff
#print axioms Calibration.realIntervals

-- The ordinary function interpretation and matching inequality
#print axioms Calibration.functions
#print axioms Calibration.matching_bound

-- the two statements of Baumgartner/Statement.lean
#print axioms Baumgartner.fromPowerSupercompact
#print axioms Baumgartner.fromSupercompact
-- inside a model
#print axioms Textbook.exists_rationals
#print axioms Textbook.of_internal
-- large cardinals
#print axioms OwnReading.supercompact_package
#print axioms OwnReading.reflect
#print axioms OwnReading.inaccessibles
#print axioms OwnReading.model_inside
-- Section 2 of the manuscript, and (∗∗)
#print axioms Manuscript.row
#print axioms Manuscript.sparse
#print axioms Manuscript.prediction
#print axioms Manuscript.starstar
#print axioms Pairing.a_iff_nm
#print axioms Pairing.avoids_iff
#print axioms Pairing.starstar_of_nm
#print axioms exists_dense
#print axioms Pairing.starstar_of_avoids
#print axioms OwnReading.isZFC_of
#print axioms Manuscript.StarStar.star
#print axioms Manuscript.commonException_iff
#print axioms Manuscript.commonException
