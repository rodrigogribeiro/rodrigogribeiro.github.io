------------------------------------------------------------------------
-- The whole formalization of "A Construção dos Números" (Jamil Ferreira),
-- one module per chapter.
------------------------------------------------------------------------

module Everything where

import Ch1Preliminaries   -- 1 Preliminaries
import Ch2Naturals        -- 2 Natural numbers
import Ch3Integers        -- 3 Integers
import Ch4Rationals       -- 4 Rational numbers
import Classical          -- excluded middle (used from Chapter 5 on)
import Ch5Reals           -- 5 Real numbers
import Ch6Complex         -- 6 Complex numbers

-- Beyond the book: the reals as Cauchy sequences
import CauchyReals        -- constructive (--safe): Bishop-regular Cauchy sequences
import CauchyDedekind     -- comparison with the Dedekind cuts of Chapter 5
