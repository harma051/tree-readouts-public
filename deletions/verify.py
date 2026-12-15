"""Rebuild all Lean files in a fresh folder using the standard library."""

import os
import shutil
import subprocess
import sys
from pathlib import Path
from uuid import uuid4


def main():
    root = Path(__file__).resolve().parent
    exe = shutil.which(sys.argv[1] if len(sys.argv) > 1 else "lean")
    if not exe:
        raise SystemExit(
            "Pass the path to Lean 4.19.0 or install the pinned toolchain."
        )
    lean = os.path.abspath(exe)
    build = root / (".proof-" + uuid4().hex)
    build.mkdir()
    try:
        shutil.copyfile(root / "lean-toolchain", build / "lean-toolchain")
        version = subprocess.check_output(
            [lean, "--version"], cwd=build, text=True
        ).strip()
        print(version, flush=True)
        if "version 4.19.0," not in version:
            raise RuntimeError("Need Lean 4.19.0")
        reports_expected = {
            "Threshold": 2, "Deck": 0, "Layer": 0, "Field": 0,
            "Trees": 0, "Singles": 0, "Exact": 2, "Determinant": 1,
            "Coefficients": 0, "Witness": 3, "Padding": 1, "Middle": 1,
            "Marks": 1, "Twin": 3, "Ports": 0, "Intertwine": 1,
            "Experiments": 2, "Hierarchy": 2, "SizeBounds": 2,
            "Signals": 0, "Spine": 0, "Matched": 0,
            "Positions": 0, "Offers": 0, "Adaptive": 1, "Profiles": 3,
            "Simultaneous": 2, "AnySize": 2,
            "DeckRelay": 2, "DeckSchedule": 1, "SplitFlags": 1, "DeckUniversality": 3,
            "VertexSum": 0, "WalkAction": 0, "ShortWalks": 1, "Rows": 0,
            "Canopy": 0, "Rounds": 1, "Depth": 1,
            "Bags": 0, "Geometry": 0, "Branches": 0, "Promotion": 0,
            "DistanceColors": 0, "ChildMatch": 0, "Assembly": 0,
            "Reconstruction": 2, "AllWalks": 2,
            "Overlap": 1, "Charts": 0, "Forests": 0, "Cut": 1, "Exchange": 0,
            "Amplify": 2, "Bands": 0, "Inventory": 0, "Leading": 4,
            "Eccentric": 1, "Pieces": 0, "Mix": 0, "CenterEdge": 0,
            "LocalColors": 0, "Arrange": 1, "Red": 0, "MarkStep": 0,
            "Extremes": 1, "UniformRounds": 0, "Thresholds": 2,
            "SwapPath": 0, "Orbit": 0, "OrbitBound": 3,
            "Motion": 0, "LateSplit": 3, "RowCode": 0, "Eighteen": 2,
            "Probe": 1, "Response": 0, "Transfer": 1, "Source": 1,
            "ParityWalk": 0, "Midpoint": 1, "Reversal": 1,
            "Interior": 1, "TwoSites": 1, "Diagonal": 1,
            "Cauchy": 0, "Impulse": 1, "Excursion": 1, "Central": 1,
            "TraceParts": 1, "TraceResult": 1,
            "Socket": 1, "Ink": 0, "InkStep": 1, "InkMark": 0,
            "Strata": 0, "InkRise": 0, "InkLift": 1, "InkBase": 2, "Cutoffs": 1,
            "Staircase": 1, "Flat": 0, "BackEdge": 1, "Unlabelled": 1,
            "Speedup": 2,
            "PathMetric": 0,
            "MetricLink": 0, "Bounds": 2,
            "JoinMarks": 0, "LongStem": 0, "EveryRound": 1,
            "SpectralSplit": 1, "AllSpectral": 2,
            "AtThree": 0, "Cone": 0, "Nine": 0, "Graft": 0,
            "Plans": 2, "Limits": 3, "Compact": 2,
            "Expansion": 1, "Collective": 4, "Layers": 0,
            "Channels": 2, "Messages": 2,
            "Mixed": 0, "Fifth": 1, "Tuning": 1, "Alphabet": 0,
            "Reading": 1, "Tiles": 0, "Ten": 1,
            "Marginal": 0, "Sums": 2, "Width": 2, "Combined": 1,
            "Catalog": 0, "Masks": 0, "Inside": 0, "Outside": 0,
            "FiniteCases": 0, "Header": 0, "EvenSplit": 1, "Mass": 1, "PairRows": 1, "ShellSum": 0,
            "Record": 0, "Coverage": 1, "Context": 1,
            "ShellTransport": 0, "ColoredRows": 0, "LiftRows": 1, "SeedCost": 0,
            "Tones": 0,
            "Woods": 0, "ToneCut": 0, "ToneGap": 0, "ToneRise": 2,
            "UniformBound": 5, "SmallOrbits": 1, "UniformOrbits": 4,
            "CommonPart": 2,
            "Corridor": 0, "ChainCredit": 1, "Spacing": 3, "LongArms": 0,
            "CentralRoot": 0, "AtDistance": 3, "FirstDistance": 1,
            "FourPoint": 0, "ShortCycles": 0, "Circulation": 0, "Trails": 1,
            "PathRows": 0, "ParityBound": 1, "OddRows": 0, "FirstLaw": 2,
            "PaddingColors": 0, "ExactSize": 1, "AllSizes": 3,
            "FullProfiles": 1, "TotalVariation": 3, "MinimumCenters": 3,
            "RoundZero": 1,
            "RowGap": 1, "RowSharp": 2, "RowAfter": 3,
            "Quarters": 1, "NoMix": 1, "Corners": 0, "CenterDegree": 2, "Five": 2,
            "Shapes": 1, "Rectangle": 2, "Narrow": 1, "NarrowTrees": 1,
            "Sharing": 0, "Reserve": 1, "Frame": 0, "Budget": 0, "Unary": 1,
            "ReadFrame": 0, "CappedLaw": 2,
            "TightExchange": 1, "TightCorners": 1, "FourBranches": 2,
            "CappedRise": 2, "Twenty": 1, "NarrowOrbit": 1,
            "NineTest": 0, "BranchShapes": 0, "SeedForm": 1, "Shuffle": 0,
            "Deals": 0, "Subdeals": 0, "NormalForm": 1, "TwigIso": 1,
            "UniqueMinimum": 2, "UniqueOrbit": 1,
            "Thin": 0, "Buckets": 0, "Lenses": 0, "LensTwelve": 0,
            "Windows": 0, "RemoteRows": 0, "RemoteTest": 0, "Isolated": 0,
            "NoTriple": 0, "PairScreens": 0, "ThinMass": 1, "UniformDegrees": 3, "UniformOrbitCaps": 2,
            "EdgeNine": 0, "EdgeTen": 0, "CentralCases": 1, "SmallShape": 1,
            "CentralForm": 0, "TwoTables": 2,
            "TenCases": 0, "TenTrace": 1, "TwoTen": 3,
            "SevenTrace": 0, "SevenTrade": 1, "WalkTransport": 0,
            "ForcedWalks": 2, "SharpMoments": 3, "OrbitReturns": 3,
            "Bipartition": 2, "OneMore": 2, "CappedGap": 3,
            "RimTwenty": 0, "Eleven": 1, "UniqueTwenty": 1,
            "CappedOrders": 4, "VertexTrace": 1, "NextMoment": 4,
            "RectColumns": 1, "RectTrace": 1, "MomentRange": 3,
            "DelayStage": 3, "ManyLengths": 6,
            "SilentSeed": 2, "SilentSteps": 2, "SpectralCost": 3,
            "Blind": 2, "ExchangeCost": 4,
            "Crowding": 1, "Pouches": 0, "Clashes": 1,
            "OddInterior": 0, "TripleInterior": 1, "NoNineteen": 2,
            "Swaps": 0, "Diagonals": 0, "Crossing": 0,
            "Dressing": 0, "Nesting": 1, "NearShapes": 2,
            "WalkSeries": 0, "FirstTerms": 0, "Returns": 0,
            "FourReturns": 2, "ShapeStates": 0, "Detection": 1,
            "WalkMessages": 0, "BranchTraces": 1, "WholeTrace": 2,
            "Unrestricted": 2, "SharpPrefix": 4, "SpectralBand": 2,
            "ReturnParity": 1, "Descent": 3, "ThreeRounds": 4, "ReducedInputs": 5,
            "TwentyReturns": 6,
        }
        sources = {path.stem for path in root.glob("*.lean")} | {"Twin"}
        if sources != set(reports_expected):
            raise RuntimeError(f"Check module list: {sources ^ set(reports_expected)}")
        for name, number in reports_expected.items():
            file = name + ".lean"
            source = root.parent / "walk-cubes" if name == "Twin" else root
            shutil.copyfile(source / file, build / file)
            result = subprocess.run(
                [lean, "-DwarningAsError=true", "-o", name + ".olean", file],
                cwd=build,
                env=dict(os.environ, LEAN_PATH=str(build)),
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                encoding="utf-8",
            )
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            reports = [line for line in result.stdout.splitlines() if "axioms" in line]
            if len(reports) != number:
                raise RuntimeError("Missing axiom reports")
            for line in reports:
                if "does not depend on any axioms" in line:
                    continue
                if "depends on axioms: [" not in line or not set(
                    line.split("[")[1].rstrip("]").split(", ")
                ) <= {"propext", "Quot.sound", "Classical.choice"}:
                    raise RuntimeError(line)
        print(
            f"PASS: {len(reports_expected)} Lean modules and "
            f"{sum(reports_expected.values())} selected axiom reports"
        )
    finally:
        for file in build.iterdir():
            file.unlink()
        build.rmdir()


if __name__ == "__main__":
    main()
