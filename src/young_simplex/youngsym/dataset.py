"""Sampling utilities for witness benchmarking."""
from __future__ import annotations

import random
from typing import Dict, List

from young_simplex.youngsym.features import feature_vector
from young_simplex.youngsym.states import (
    add_depolarizing_noise,
    random_biseparable_state,
    random_generic_state,
    random_separable_state,
)


class Sample:
    """Container for a single labelled sample."""

    def __init__(self, rho, label: str, features: Dict[str, float]):
        self.rho = rho
        self.label = label
        self.features = features


def generate_samples(
    d: int,
    n_per_class: int,
    seed: int | None = None,
    include_ppt: bool = True,
) -> List[Sample]:
    rng = random.Random(seed)
    random.seed(seed)

    samples: List[Sample] = []
    genuine_generators = {
        "ghz": lambda: _ghz_density(d),
        "w": lambda: _w_density(d),
    }
    if d >= 3:
        genuine_generators["antisymmetric"] = lambda: _antisymmetric_density(d)

    for _ in range(n_per_class):
        rho = random_separable_state(d)
        samples.append(Sample(rho, "separable", feature_vector(rho, d, include_ppt=include_ppt)))

    partitions = [(0, 1), (1, 2), (0, 2)]
    for idx in range(n_per_class):
        part = partitions[idx % len(partitions)]
        rho = random_biseparable_state(d, partition=part)
        samples.append(
            Sample(rho, "biseparable", feature_vector(rho, d, include_ppt=include_ppt))
        )

    for name, gen in genuine_generators.items():
        base_rho = gen()
        for _ in range(n_per_class):
            noise = rng.uniform(0.0, 0.05)
            noisy = add_depolarizing_noise(base_rho, noise, d)
            samples.append(
                Sample(noisy, name, feature_vector(noisy, d, include_ppt=include_ppt))
            )

    for _ in range(n_per_class):
        rho = random_generic_state(d)
        samples.append(
            Sample(rho, "random_pure", feature_vector(rho, d, include_ppt=include_ppt))
        )

    return samples


def _ghz_density(d: int):
    from young_simplex.youngsym.states import density_from_state, ghz_state

    return density_from_state(ghz_state(d))


def _w_density(d: int):
    from young_simplex.youngsym.states import density_from_state, w_state

    return density_from_state(w_state(d))


def _antisymmetric_density(d: int):
    from young_simplex.youngsym.states import antisymmetric_state, density_from_state

    return density_from_state(antisymmetric_state(d))


